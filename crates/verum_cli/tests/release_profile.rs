//! Exercise profile selection before cache lookup and at the LLVM pass manager.
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};
use verum_cli::config::{LanguageProfile, Manifest, create_default_manifest};
use verum_compiler::options::{BuildProfile, CompilerOptions};

const COG: &str = "[cog]\nname = \"profile_probe\"\nversion = \"0.1.0\"\n";
const ENTRY: &str = "fn main() { debug_assert({ print(11); true }); print(22); }\n";

fn manifest(root: &Path, fields: &str) -> Manifest {
    let path = root.join("Verum.toml");
    fs::write(&path, format!("{COG}{fields}")).unwrap();
    Manifest::from_file(&path).unwrap()
}

fn cli(root: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    for (key, _) in std::env::vars_os() {
        if key
            .to_string_lossy()
            .to_ascii_uppercase()
            .starts_with("VERUM_")
        {
            cmd.env_remove(key);
        }
    }
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    cmd.current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("NO_COLOR", "1");
    cmd
}

fn expect(output: Output, debug: bool) {
    assert!(output.status.success(), "{output:?}");
    let expected = if debug { "11\n22\n" } else { "22\n" };
    assert_eq!(output.stdout, expected.as_bytes(), "{output:?}");
}

#[test]
fn absent_and_sparse_release_profiles_match_generated_defaults_and_keep_explicit_levels() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let generated = create_default_manifest("profile_probe", false, LanguageProfile::Application);
    for (fields, debug_info) in [
        ("", false),
        ("[profile.dev]\nopt_level = 1\n", false),
        ("[profile.release]\ndebug = true\n", true),
    ] {
        let read = manifest(root, fields);
        assert_eq!(read.profile.release.opt_level, 3);
        assert_eq!(
            read.profile.release.opt_level,
            generated.profile.release.opt_level
        );
        assert_eq!(read.profile.release.tier, generated.profile.release.tier);
        assert!(!read.profile.release.debug_assertions);
        let mut opts = CompilerOptions::default();
        read.apply_profile(BuildProfile::Release, &mut opts);
        assert_eq!(opts.debug_info, debug_info);
        read.apply_profile(BuildProfile::Dev, &mut opts);
        assert!(opts.debug_info);
    }
    let read = manifest(
        root,
        "[profile.dev]\ndebug = false\n[profile.release]\ndebug = false\nopt_level = 0\n",
    );
    for profile in [BuildProfile::Dev, BuildProfile::Release] {
        let mut opts = CompilerOptions::default();
        read.apply_profile(profile, &mut opts);
        assert!(!opts.debug_info);
        assert!(
            opts.debug_assertions_override
                .unwrap_or(opts.optimization_level == 0)
        );
    }
    for level in 0..=3 {
        let read = manifest(
            root,
            &format!("[profile.release]\nopt_level = {level}\ndebug_assertions = true\n"),
        );
        let mut opts = CompilerOptions::default();
        read.apply_profile(BuildProfile::Release, &mut opts);
        assert_eq!(opts.build_profile, Some(BuildProfile::Release));
        assert_eq!(opts.optimization_level, level);
        assert!(opts.debug_assertions_override.unwrap_or(level == 0));
    }
    fs::write(
        root.join("Verum.toml"),
        format!("{COG}[profile.release]\nopt_level = 4\n"),
    )
    .unwrap();
    let error = Manifest::from_file(&root.join("Verum.toml")).unwrap_err();
    assert!(error.to_string().contains("opt_level"), "{error}");
    fs::write(
        root.join("Verum.toml"),
        format!("{COG}[profile.release]\nopt_level = \"\"\n"),
    )
    .unwrap();
    assert!(Manifest::from_file(&root.join("Verum.toml")).is_err());
}

#[test]
fn named_linker_profile_is_independent_of_level_and_directory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/main.vr"), "fn main() {}\n").unwrap();
    for (flags, section) in [
        (&[][..], "dev"),
        (&["--profile", "dev"][..], "dev"),
        (&["--profile", "debug"][..], "dev"),
        (&["--profile", "release"][..], "release"),
        (&["--release"][..], "release"),
    ] {
        // Only the selected section has an invalid target. Neither the optimization
        // level nor the name of the output directory identifies that section.
        manifest(
            root,
            &format!(
                "[profile.dev]\nopt_level = 3\n[profile.release]\nopt_level = 0\n[profile.{section}.linker]\ntarget = \"\"\n"
            ),
        );
        let output = cli(root)
            .args(["build", "--emit-obj"])
            .args(flags)
            .output()
            .unwrap();
        assert!(!output.status.success(), "{output:?}");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(
            stderr.contains("[linker].target must be a nonempty triple"),
            "{output:?}"
        );
    }
}

#[test]
fn project_interpreter_keeps_profile_assertion_policies_apart_even_at_equal_levels() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/main.vr"), ENTRY).unwrap();
    for fields in [
        "",
        "[profile.release]\nopt_level = 0\ndebug_assertions = false\n",
    ] {
        manifest(root, fields);
        for release in [false, true, false, true] {
            let mut cmd = cli(root);
            cmd.args(["run", "--interp"]);
            if release {
                cmd.arg("--release");
            }
            expect(cmd.output().unwrap(), !release);
        }
    }
}

#[test]
fn release_reaches_the_file_preflight_and_all_interpreted_buffers() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::write(root.join("probe.vr"), ENTRY).unwrap();
    for release in [false, true, false, true] {
        let mut cmd = cli(root);
        cmd.args(["run", "--interp"]);
        if release {
            cmd.arg("--release");
        }
        expect(cmd.arg("probe.vr").output().unwrap(), !release);
    }
    let header = "// /// script\n// [profile]\n// opt-level = 0\n// ///\n";
    let explicit = format!("{header}debug_assert({{ print(11); true }}); print(22);");
    for (script, debug) in [
        (
            "debug_assert(false, \"unreachable in release\"); print(22);",
            false,
        ),
        (explicit.as_str(), true),
    ] {
        expect(
            cli(root)
                .args(["run", "--release", "-e", script])
                .output()
                .unwrap(),
            debug,
        );
        for named in [false, true] {
            let mut cmd = cli(root);
            cmd.args(["run", "--interp", "--release"]);
            if named {
                cmd.args(["--stdin-filepath", "buffer.vr"]);
            }
            let mut child = cmd
                .arg("-")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(script.as_bytes())
                .unwrap();
            expect(child.wait_with_output().unwrap(), debug);
        }
    }
    fs::write(root.join("probe.vr"), format!("{header}{ENTRY}")).unwrap();
    expect(
        cli(root)
            .args(["run", "--release", "probe.vr"])
            .output()
            .unwrap(),
        true,
    );
}

fn check_object(output: Output, path: &Path, expected: &str, debug_info: bool) {
    assert!(output.status.success(), "{output:?}");
    let trace = std::str::from_utf8(&output.stderr).unwrap();
    assert!(
        trace.contains(&format!("[verum-passes] running: {expected} (")),
        "{trace}"
    );
    let optimization = if expected == "always-inline,globaldce" {
        "unoptimized"
    } else {
        "optimized"
    };
    let symbols = if debug_info { " + debuginfo" } else { "" };
    assert!(
        trace.contains(&format!("[{optimization}{symbols}] target(s) in ")),
        "{trace}"
    );
    assert!(path.metadata().unwrap().len() > 0);
    #[cfg(feature = "embedded-aot")]
    {
        use verum_llvm::{
            memory_buffer::MemoryBuffer,
            object_file::{Object, ObjectSection},
        };
        let object = MemoryBuffer::create_from_file(path)
            .unwrap()
            .create_object_file()
            .unwrap();
        let metadata = object.native_metadata().unwrap();
        let found = metadata.sections().any(|section| {
            section.size() > 0
                && matches!(
                    section.name(),
                    Ok(".debug_info" | "__debug_info" | ".debug$S")
                )
        });
        assert_eq!(found, debug_info, "debug information for {path:?}: {trace}");
    }
    #[cfg(not(feature = "embedded-aot"))]
    let _ = debug_info;
    fs::remove_file(path).unwrap();
}

#[test]
fn release_build_selects_the_requested_llvm_passes_and_release_output() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/main.vr"), "fn main() {}\n").unwrap();
    let object = root.join("target/release/profile_probe.o");
    for (fields, expected, debug_info) in [
        ("debug = true", "globaldce,default<O3>", true),
        ("opt_level = 0\n[codegen]", "always-inline,globaldce", false),
        (
            "debug = true\n[codegen]\ndebug_info = \"none\"",
            "globaldce,default<O3>",
            false,
        ),
        (
            "debug = false\n[codegen]\ndebug_info = \"line\"",
            "globaldce,default<O3>",
            true,
        ),
        (
            "opt_level = 1\ndebug = false",
            "globaldce,default<O1>",
            false,
        ),
        ("opt_level = 2\ndebug = true", "globaldce,default<O2>", true),
    ] {
        manifest(root, &format!("[profile.release]\n{fields}\n"));
        let output = cli(root)
            .args(["build", "--release", "--emit-obj"])
            .env("VERUM_TRACE_PASSES", "1")
            .output()
            .unwrap();
        check_object(output, &object, expected, debug_info);
    }
}

#[test]
fn single_file_build_uses_the_same_explicit_profile_defaults() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let object = root.join("probe.o");
    let script = "// /// script\n// [profile]\n// opt-level = 0\n// ///\n";
    for (flags, header, expected, debug_info) in [
        (&["--release"][..], "", "globaldce,default<O3>", false),
        (
            &["--profile", "dev"][..],
            "",
            "always-inline,globaldce",
            true,
        ),
        (&["--release"][..], script, "always-inline,globaldce", false),
    ] {
        fs::write(root.join("probe.vr"), format!("{header}fn main() {{}}\n")).unwrap();
        let output = cli(root)
            .args(["build", "--emit-obj"])
            .args(flags)
            .arg("probe.vr")
            .env("VERUM_TRACE_PASSES", "1")
            .output()
            .unwrap();
        check_object(output, &object, expected, debug_info);
    }
}

#[test]
fn explicit_debug_mode_overrides_profile_and_command_line_wins_last() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/main.vr"), "fn main() {}\n").unwrap();
    let fields = "[profile.dev]\ndebug = false\n";
    for (mode, flags, expected) in [
        ("", &[][..], "none"),
        ("[codegen]\ndebug_info = \"full\"\n", &[][..], "full"),
        (
            "[codegen]\ndebug_info = \"none\"\n",
            &["-Z", "codegen.debug_info=line"][..],
            "line",
        ),
    ] {
        manifest(root, &format!("{fields}{mode}"));
        let output = cli(root)
            .args(["config", "show", "--json"])
            .args(flags)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(json["features"]["codegen"]["debug_info"], expected);
    }
    let output = cli(root)
        .args([
            "build",
            "--release",
            "--emit-obj",
            "-Z",
            "codegen.debug_info=line",
        ])
        .env("VERUM_TRACE_PASSES", "1")
        .output()
        .unwrap();
    check_object(
        output,
        &root.join("target/release/profile_probe.o"),
        "globaldce,default<O3>",
        true,
    );
    let bad = cli(root)
        .args(["config", "show", "-Z", "codegen.debug_info=invalid"])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("debug_info"));
}
