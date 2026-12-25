//! A native build must satisfy the requested optimization and artifact contract.
use std::{fs, process::Command};

fn probe() -> (tempfile::TempDir, std::path::PathBuf) {
    let project = tempfile::tempdir().unwrap();
    let input = project.path().join("pass_probe.vr");
    fs::write(&input, "fn main() {}\n").unwrap();
    (project, input)
}

#[test]
fn a_host_artifact_cannot_certify_an_invalid_device_backend() {
    let (project, input) = probe();
    fs::write(
        &input,
        "@device(gpu) fn kernel(a: Int) -> Int { a + 1 }\npublic fn main() -> Int { kernel(41) }\n",
    )
    .unwrap();
    let artifact = project.path().join("terminal");
    let emit = |mode: &str, selection: &str| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .arg("build")
            .arg(&input)
            .args([mode, selection, "--gpu-backend", "unknown-device", "-o"])
            .arg(&artifact)
            .env("NO_COLOR", "1")
            .output()
            .unwrap()
    };
    for mode in ["--emit-obj", "--emit-asm"] {
        let cpu = emit(mode, "--no-gpu");
        assert!(cpu.status.success(), "{mode}: {cpu:?}");
        assert!(!fs::read(&artifact).unwrap().is_empty());
        fs::write(&artifact, b"previous artifact").unwrap();
        let gpu = emit(mode, "--gpu");
        assert!(
            gpu.status.code().is_some() && !gpu.status.success(),
            "{mode}: {gpu:?}"
        );
        let message = String::from_utf8_lossy(&gpu.stderr);
        assert!(
            message.contains("Unknown GPU backend") && message.contains("unknown-device"),
            "{mode}: {message}"
        );
        assert_eq!(fs::read(&artifact).unwrap(), b"previous artifact");
    }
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

#[test]
fn terminal_emit_flags_are_exclusive_and_output_is_not_a_binary_override() {
    let (project, input) = probe();
    for flags in [
        ["--emit-obj", "--emit-asm"],
        ["--emit-obj", "--emit-llvm"],
        ["--emit-obj", "--emit-bc"],
        ["--emit-obj", "--emit-vbc"],
        ["--output", "pass_probe.o"],
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .arg("build")
            .arg(&input)
            .args(flags)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{flags:?}: {output:?}");
        assert!(!input.with_extension("o").exists());
    }
}

#[test]
fn bare_metal_emit_is_atomic_and_needs_no_linker_or_board() {
    let (project, input) = probe();
    let path = project.path().join("out/app.o");
    let build = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .arg("build")
            .arg(&input)
            .args(args)
            .env("NO_COLOR", "1")
            .env("VERUM_USE_SYSTEM_LINKER", "1")
            .output()
            .unwrap()
    };
    for (triple, cpu, machine) in [
        ("thumbv7em-none-eabi", "cortex-m4", 40u16),
        ("riscv32-unknown-elf", "generic-rv32", 243),
    ] {
        let output = build(&[
            "--target",
            triple,
            "--target-cpu",
            cpu,
            "--emit-obj",
            "-o",
            "out/app.o",
        ]);
        assert!(output.status.success(), "{output:?}");
        let bytes = fs::read(&path).unwrap();
        assert!(bytes.starts_with(b"\x7fELF\x01\x01"));
        assert_eq!(&bytes[16..18], &1u16.to_le_bytes());
        assert_eq!(&bytes[18..20], &machine.to_le_bytes());
        assert!(!input.with_extension("o").exists());
    }
    let good = fs::read(&path).unwrap();
    for (flag, value) in [
        ("--target-cpu", "cpu-does-not-exist"),
        ("--target-features", "+verum-unknown"),
        ("--target-features", "m,c"),
        ("--target-cpu", ""),
        ("--target-features", " "),
    ] {
        let output = build(&[
            "--target",
            "riscv32-unknown-elf",
            flag,
            value,
            "--emit-obj",
            "--output",
            "out/app.o",
        ]);
        assert!(
            output.status.code().is_some() && !output.status.success(),
            "{output:?}"
        );
        assert_eq!(fs::read(&path).unwrap(), good);
    }
    let output = build(&[
        "--target",
        "notarget-unknown-none",
        "--emit-obj",
        "--output",
        "out/app.o",
    ]);
    assert!(
        output.status.code().is_some() && !output.status.success(),
        "{output:?}"
    );
    assert_eq!(fs::read(&path).unwrap(), good);
    let source = fs::read(&input).unwrap();
    let output = build(&["--emit-obj", "-o", "./pass_probe.vr"]);
    assert!(
        output.status.code().is_some() && !output.status.success(),
        "{output:?}"
    );
    assert_eq!(fs::read(&input).unwrap(), source);
    let output = build(&["--emit-asm", "--output", "out/app.s"]);
    assert!(output.status.success(), "{output:?}");
    assert!(project.path().join("out/app.s").metadata().unwrap().len() > 0);
    assert!(!input.with_extension("s").exists());
}

#[test]
fn a_cpu_alone_is_not_a_firmware_profile() {
    let (project, input) = probe();
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(project.path())
        .arg("build")
        .arg(&input)
        .args(["--target", "riscv32-unknown-elf"])
        .env_remove("VERUM_USE_SYSTEM_LINKER")
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(
        output.status.code().is_some() && !output.status.success(),
        "{output:?}"
    );
    let message = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    for expected in [
        "riscv32-unknown-elf",
        "linker_script",
        "startup_object",
        "--emit-obj",
    ] {
        assert!(message.contains(expected), "{message}");
    }
}

#[test]
fn object_help_and_project_outputs_match_single_file_semantics() {
    let help = Command::new(env!("CARGO_BIN_EXE_verum"))
        .args(["build", "--help"])
        .output()
        .unwrap();
    assert!(help.status.success(), "{help:?}");
    let text = String::from_utf8_lossy(&help.stdout);
    for word in [
        "--emit-obj",
        "--emit-asm",
        "-o, --output",
        "--target-cpu",
        "--target-features",
        "relocatable",
    ] {
        assert!(text.contains(word), "{text}");
    }
    let (temp, input) = probe();
    let project = temp.path().join("app");
    fs::create_dir_all(project.join("src")).unwrap();
    fs::rename(input, project.join("src/main.vr")).unwrap();
    fs::write(project.join("Verum.toml"), "[cog]\nname = 'probe'\nversion = '0.1.0'\n[llvm]\ntarget_triple = 'riscv32-unknown-elf'\ntarget_cpu = 'must-be-overridden'\ntarget_features = '+must-be-overridden'\n").unwrap();
    let build = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(temp.path())
            .args([
                "build",
                "app",
                "--emit-obj",
                "--target-cpu",
                "generic-rv32",
                "--target-features=+m,+c",
            ])
            .args(args)
            .env("NO_COLOR", "1")
            .output()
            .unwrap()
    };
    for (args, path) in [
        (&[][..], project.join("target/debug/probe.o")),
        (
            &["--output", "explicit.o"][..],
            temp.path().join("explicit.o"),
        ),
    ] {
        let output = build(args);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(&fs::read(path).unwrap()[18..20], &243u16.to_le_bytes());
    }
    assert!(!project.join("explicit.o").exists());
    assert!(!project.join("target/debug/probe").exists());
}
