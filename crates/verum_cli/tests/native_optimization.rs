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
    use verum_compiler::options::EmitMode;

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
    let build = |emit: Option<&str>| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(project.path())
            .args(["build", "--target", target])
            .args(emit)
            .arg(&input)
            .env("NO_COLOR", "1")
            .env("PATH", project.path())
            .env("VERUM_USE_SYSTEM_LINKER", "1")
            .env("VERUM_NO_RUNTIME_ARCHIVE", "1")
            .env_remove("VERUM_PASSES_OVERRIDE")
            .output()
            .unwrap()
    };
    let output = build(None);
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

    // The embedded compiler reads the linker configuration in-process.
    // The standalone worker inherits VERUM_USE_SYSTEM_LINKER from the CLI.
    #[cfg(feature = "embedded-aot")]
    fs::write(
        project.path().join("Verum.toml"),
        "[linker]\nuse_lld = false\n",
    )
    .unwrap();
    for mode in [EmitMode::Object, EmitMode::Assembly] {
        let path = input.with_extension(mode.meta().extension);
        // A leftover object from the failed link cannot satisfy this check.
        fs::write(&path, b"").unwrap();
        #[cfg(feature = "embedded-aot")]
        {
            use verum_compiler::{
                options::CompilerOptions, pipeline::CompilationPipeline, session::Session,
            };
            let options = CompilerOptions {
                input: input.clone(),
                output: executable.clone(),
                target_triple: Some(target.into()),
                emit_mode: mode,
                ..CompilerOptions::default()
            };
            let mut session = Session::new(options);
            let emitted = CompilationPipeline::new(&mut session)
                .run_native_compilation()
                .unwrap();
            assert_eq!(emitted, path);
        }
        #[cfg(not(feature = "embedded-aot"))]
        {
            let flag = format!("--emit-{}", mode.meta().name);
            let output = build(Some(&flag));
            assert!(output.status.success(), "{flag}: {output:?}");
        }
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
fn terminal_outputs_cannot_alias_the_source_after_creating_directories() {
    let (temp, input) = probe();
    let original = fs::read(&input).unwrap();
    let build = |mode: &str, path: &str| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(temp.path())
            .arg("build")
            .arg(&input)
            .args([mode, "-o", path])
            .env("NO_COLOR", "1")
            .output()
            .unwrap()
    };
    let refuse = |mode: &str, path: &str| {
        let out = build(mode, path);
        assert!(out.status.code().is_some() && !out.status.success(), "{out:?}");
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert!(diagnostic.contains("Output would overwrite input"), "{out:?}");
        assert_eq!(fs::read(&input).unwrap(), original);
    };
    refuse("--emit-obj", "missing/../pass_probe.vr");
    fs::hard_link(&input, temp.path().join("alias")).unwrap();
    refuse("--emit-asm", "alias");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(".", temp.path().join("linked")).unwrap();
        refuse("--emit-obj", "linked/new/../pass_probe.vr");
        std::os::unix::fs::symlink(&input, temp.path().join("linked-input")).unwrap();
        refuse("--emit-asm", "linked-input");
    }

    // The same shape is legal for a distinct output, including a rebuild.
    let destination = temp.path().join("result.o");
    let out = build("--emit-obj", "new-dir/../result.o");
    assert!(out.status.success(), "{out:?}");
    assert!(!fs::read(&destination).unwrap().is_empty());
    fs::write(&destination, b"previous").unwrap();
    let out = build("--emit-obj", "another-dir/../result.o");
    assert!(out.status.success(), "{out:?}");
    assert_ne!(fs::read(&destination).unwrap(), b"previous");
    assert_eq!(fs::read(&input).unwrap(), original);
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

    // options.input is the src directory here. Protect the selected entry,
    // sibling source and manifest even when -o is relative to the caller.
    fs::write(project.join("src/helper.vr"), "fn helper() -> Int { 7 }\n").unwrap();
    for path in ["app/src/main.vr", "app/src/helper.vr", "app/Verum.toml"] {
        let file = temp.path().join(path);
        let bytes = fs::read(&file).unwrap();
        let out = build(&["--output", path]);
        assert!(out.status.code().is_some() && !out.status.success(), "{out:?}");
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert!(diagnostic.contains("Output would overwrite"), "{path}: {out:?}");
        assert_eq!(fs::read(&file).unwrap(), bytes);
    }
}

#[test]
fn target_word_queries_do_not_pull_archive_startup_into_firmware() {
    let (dir, source) = probe();
    let object = dir.path().join("word.o");
    let build = |target: &str, cpu: &str, program: &str| {
        fs::write(&source, program).unwrap();
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .arg("build")
            .arg(&source)
            .args([
                "--release",
                "--strict-codegen",
                "--target",
                target,
                "--target-cpu",
                cpu,
                "--emit-obj",
                "-o",
            ])
            .arg(&object)
            .env("NO_COLOR", "1")
            .output()
            .unwrap()
    };
    for (target, cpu) in [
        ("avr-unknown-none", "atmega328p"),
        ("thumbv7em-none-eabihf", "cortex-m4"),
        ("riscv64-unknown-elf", "generic-rv64"),
    ] {
        // The name identity also occurs in the standard library.
        let out = build(
            target,
            cpu,
            r#"
            fn identity(x: ISize) -> ISize { x }
            public fn main() -> Int { identity(ISize.MIN) as Int }
        "#,
        );
        assert!(out.status.success(), "{target}: {out:?}");
        // Fixed-width constants must not acquire a dependency on unrelated
        // archive initializers just because a member name also occurs there.
        for expr in ["Int.MIN", "UInt32.BITS as Int", "UInt64.MAX as Int"] {
            let program = format!("public fn main() -> Int {{ {expr} }}");
            let constant = build(target, cpu, &program);
            assert!(constant.status.success(), "{target} {expr}: {constant:?}");
        }
        let original = fs::read(&object).unwrap();
        assert!(original.starts_with(b"\x7fELF"));
        let refusal = build(
            target,
            cpu,
            r#"
            static mut DEVICE_SLOT: Int = 12;
            public fn main() -> Int { DEVICE_SLOT }
        "#,
        );
        assert!(
            refusal.status.code().is_some() && !refusal.status.success(),
            "{refusal:?}"
        );
        let message = String::from_utf8_lossy(&refusal.stderr);
        assert!(
            message.contains("target startup") || message.contains("target TLS"),
            "{message}"
        );
        assert_eq!(fs::read(&object).unwrap(), original);
    }
}

#[test]
fn linux_terminal_artifacts_do_not_borrow_a_host_process_abi() {
    let (dir, source) = probe();
    fs::write(
        &source,
        "fn identity(x: Int) -> Int { x }\nfn main() -> Int { identity(73) }\n",
    )
    .unwrap();
    let build = |target: &str, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_verum"))
            .current_dir(dir.path())
            .arg("build")
            .arg(&source)
            .args(["--strict-codegen", "--target", target])
            .args(args)
            .env("NO_COLOR", "1")
            .env_remove("VERUM_USE_SYSTEM_LINKER")
            .output()
            .unwrap()
    };
    let object = dir.path().join("pure.o");
    // Check the machine, class and byte order of every non-host Linux backend.
    for (target, class, encoding, machine) in [
        ("riscv64-unknown-linux-gnu", 2, 1, 243_u16),
        ("powerpc64le-unknown-linux-gnu", 2, 1, 21),
        ("loongarch64-unknown-linux-gnu", 2, 1, 258),
        ("s390x-unknown-linux-gnu", 2, 2, 22),
        ("sparcv9-unknown-linux-gnu", 2, 2, 43),
        ("mipsel-unknown-linux-gnu", 1, 1, 8),
        ("mips-unknown-linux-gnu", 1, 2, 8),
        ("ve-unknown-linux-gnu", 2, 1, 251),
    ] {
        let out = build(target, &["--emit-obj", "-o", "pure.o"]);
        assert!(out.status.success(), "{target}: {out:?}");
        let data = fs::read(&object).unwrap();
        assert_eq!(
            &data[..6],
            &[0x7f, b'E', b'L', b'F', class, encoding],
            "{target}"
        );
        let word = |offset: usize| {
            let bytes = [data[offset], data[offset + 1]];
            if encoding == 1 {
                u16::from_le_bytes(bytes)
            } else {
                u16::from_be_bytes(bytes)
            }
        };
        assert_eq!((word(16), word(18)), (1, machine), "{target}");
        assert!(data.windows(10).any(|s| s == b"verum_main"), "{target}");
    }
    let target = "riscv64-unknown-linux-gnu";
    let assembly = dir.path().join("pure.s");
    let out = build(target, &["--emit-asm", "-o", "pure.s"]);
    assert!(out.status.success(), "{out:?}");
    let listing = fs::read_to_string(&assembly).unwrap();
    assert!(listing.contains("verum_main:"), "{listing}");
    assert!(
        !listing.lines().any(|line| line.trim() == "_start:") && !listing.contains("ecall"),
        "{listing}"
    );

    // An earlier terminal artifact cannot authorize a process, with or
    // without a request for intermediate LLVM IR.
    for flags in [&[][..], &["--emit-llvm"][..]] {
        let out = build(target, flags);
        assert!(
            out.status.code().is_some() && !out.status.success(),
            "{out:?}"
        );
        let message = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stderr),
            String::from_utf8_lossy(&out.stdout)
        );
        assert!(
            message.contains("no direct Linux syscall ABI") && message.contains(target),
            "{out:?}"
        );
    }
    let good = fs::read(&object).unwrap();
    for text in [
        "fn main() { print(73); }",
        r#"extern "C" { fn getpid() -> Int32; } fn main() -> Int32 { getpid() }"#,
    ] {
        fs::write(&source, text).unwrap();
        for (mode, path) in [("--emit-obj", "pure.o"), ("--emit-asm", "pure.s")] {
            let out = build(target, &[mode, "-o", path]);
            assert!(
                out.status.code().is_some() && !out.status.success(),
                "{text}: {out:?}"
            );
            assert_eq!(fs::read(&object).unwrap(), good);
            assert_eq!(fs::read_to_string(&assembly).unwrap(), listing);
        }
    }
}
