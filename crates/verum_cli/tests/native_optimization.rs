//! A native build must satisfy the requested optimization and artifact contract.
use std::{fs, process::Command};

fn probe() -> (tempfile::TempDir, std::path::PathBuf) {
    let project = tempfile::tempdir().unwrap();
    let input = project.path().join("pass_probe.vr");
    fs::write(&input, "fn main() {}\n").unwrap();
    (project, input)
}

#[test]
fn bad_pipeline_is_a_build_error_and_a_corrected_build_succeeds() {
    let (project, input) = probe();
    let assembly = input.with_extension("s");
    let build = |passes: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .args(["build", "--emit-asm"])
            .arg(&input)
            .env("NO_COLOR", "1")
            .env("VERUM_PASSES_OVERRIDE", passes)
            .output()
            .unwrap();
        let message = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stderr),
            String::from_utf8_lossy(&output.stdout)
        );
        (output.status, message)
    };
    for (pipeline, diagnostic) in [
        (" ", "VERUM_PASSES_OVERRIDE"),
        ("globaldce,verum-missing-pass", "LLVM optimization failed"),
    ] {
        let (status, message) = build(pipeline);
        assert!(status.code().is_some() && !status.success(), "{message}");
        assert!(message.contains(diagnostic), "{message}");
        if !pipeline.trim().is_empty() {
            assert!(message.contains(pipeline), "{message}");
            assert!(message.contains("unknown"), "{message}");
        }
        assert!(!assembly.exists(), "{message}");
    }
    let (status, message) = build("globaldce,default<O2>");
    assert!(status.success(), "{message}");
    assert!(assembly.metadata().unwrap().len() > 0);
}

#[test]
fn cross_target_objects_must_not_count_as_a_linked_executable() {
    use verum_compiler::{
        options::{CompilerOptions, EmitMode},
        pipeline::CompilationPipeline,
        session::Session,
    };

    let (project, input) = probe();
    // On Linux exercise a different architecture on the same OS. Elsewhere
    // also exercise the OS boundary. Both targets have a standard profile.
    let target = if std::env::consts::ARCH == "x86_64" && std::env::consts::OS == "linux" {
        "aarch64-unknown-linux-gnu"
    } else {
        "x86_64-unknown-linux-gnu"
    };
    let executable = project.path().join("target/release/pass_probe");
    fs::create_dir_all(executable.parent().unwrap()).unwrap();
    fs::write(&executable, b"previous build").unwrap();

    // Use the real command and an empty tool search path. A probe before
    // the cross-link gate would return "No C compiler found" instead.
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(project.path())
        .args(["build", "--target", target])
        .arg(&input)
        .env("NO_COLOR", "1")
        .env("PATH", project.path())
        .env("VERUM_USE_SYSTEM_LINKER", "1")
        .env("VERUM_NO_RUNTIME_ARCHIVE", "1")
        .env_remove("VERUM_PASSES_OVERRIDE")
        .output()
        .unwrap();
    let message = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    assert!(
        output.status.code().is_some() && !output.status.success(),
        "{message}"
    );
    for phrase in [
        "System linker cannot cross-link",
        target,
        "pass_probe",
        "VERUM_USE_SYSTEM_LINKER",
    ] {
        assert!(message.contains(phrase), "{message}");
    }
    assert_eq!(fs::read(&executable).unwrap(), b"previous build");

    // Request the terminal artifacts directly through the public compiler.
    // There is no system link step for either mode.
    fs::write(
        project.path().join("Verum.toml"),
        "[linker]\nuse_lld = false\n",
    )
    .unwrap();
    for mode in [EmitMode::Object, EmitMode::Assembly] {
        let options = CompilerOptions {
            input: input.clone(),
            output: executable.clone(),
            target_triple: Some(target.into()),
            emit_mode: mode,
            ..CompilerOptions::default()
        };
        let mut session = Session::new(options);
        let path = CompilationPipeline::new(&mut session)
            .run_native_compilation()
            .unwrap();
        assert_eq!(path, input.with_extension(mode.meta().extension));
        assert!(path.metadata().unwrap().len() > 0);
        assert_eq!(fs::read(&executable).unwrap(), b"previous build");
    }
}
