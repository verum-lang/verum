//! Script preparation binds policy, project discovery and cache identity together.
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use verum_compiler::options::CompilerOptions;
use verum_compiler::pipeline::CompilationPipeline;
use verum_compiler::session::{ScriptProjectInputs, Session};

fn manifest(root: &Path, name: &str, allow: bool) -> PathBuf {
    fs::create_dir_all(root.join("src")).unwrap();
    let path = root.join("Verum.toml");
    fs::write(
        &path,
        format!(
            "[cog]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\
             [safety]\nunsafe_allowed = {allow}\n"
        ),
    )
    .unwrap();
    path
}

fn assert_siblings(entry: &Path, project: &ScriptProjectInputs, expected: &[&str]) {
    let mut session = Session::new(CompilerOptions {
        input: entry.to_owned(),
        ..CompilerOptions::default()
    });
    session
        .load_entry_snapshot("fn main() {}\n", &entry.canonicalize().unwrap(), project)
        .unwrap();
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline.load_project_modules_for_testing().unwrap();
    let paths = pipeline.loaded_project_module_paths_for_testing();
    assert!(
        paths
            .iter()
            .map(|p| p.as_str())
            .eq(expected.iter().copied()),
        "{paths:?}"
    );
}

#[test]
fn discovery_uses_the_prepared_manifest_even_if_the_file_is_replaced() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = manifest(root, "sample", true);
    let entry = root.join("src/main.vr");
    fs::write(&entry, "fn main() {}\n").unwrap();
    fs::write(root.join("src/helper.vr"), "fn helper() {}\n").unwrap();
    let canonical = entry.canonicalize().unwrap();
    let location = CompilationPipeline::project_location(&entry, &canonical).unwrap();
    let prepared = fs::read_to_string(location.policy_manifest().unwrap()).unwrap();
    assert_eq!(
        location.declaration_manifest().unwrap(),
        path.canonicalize().unwrap()
    );
    // A fresh compilation sees a different roster. Preflight must not use
    // these newer bytes to decide whether the original cog was core.
    manifest(root, "core", true);
    let before = location.script_inputs(Some(&prepared)).unwrap();
    let after = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(before.has_siblings && !after.has_siblings);
    assert_ne!(before.membership, after.membership);
    assert_siblings(&entry, &before, &["sample.helper"]);
    assert_siblings(&entry, &after, &[]);
}

#[test]
fn creation_removal_and_renaming_never_rebind_an_existing_selection() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("src")).unwrap();
    let entry = root.join("src/run.vr");
    fs::write(&entry, "fn main() {}\n").unwrap();
    fs::write(root.join("src/helper.vr"), "fn helper() {}\n").unwrap();
    let standalone = CompilationPipeline::script_project_inputs(&entry).unwrap();
    let path = manifest(root, "original-name", true);
    let first = CompilationPipeline::script_project_inputs(&entry).unwrap();
    manifest(root, "replacement", true);
    let second = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert_eq!(first.membership, second.membership);
    assert_ne!(
        first.manifest_identities().next(),
        second.manifest_identities().next()
    );
    assert_siblings(&entry, &standalone, &[]);
    assert_siblings(&entry, &first, &["original_name.helper"]);
    fs::remove_file(path).unwrap();
    assert_siblings(&entry, &second, &["replacement.helper"]);
}

#[test]
fn selected_manifest_spelling_is_stable_across_compilation() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let first = manifest(root, "first", true);
    let alternate = root.join("verum.toml");
    if alternate.exists() {
        return; // Case-insensitive volume.
    }
    fs::write(&alternate, "[cog]\nname = \"second\"\n").unwrap();
    let entry = root.join("src/main.vr");
    fs::write(&entry, "fn main() {}\n").unwrap();
    fs::write(root.join("src/helper.vr"), "fn helper() {}\n").unwrap();
    let selected = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert_eq!(
        selected.manifest_identities().next().unwrap().1,
        first.canonicalize().unwrap()
    );
    fs::remove_file(first).unwrap();
    let replacement = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert_siblings(&entry, &selected, &["first.helper"]);
    assert_siblings(&entry, &replacement, &["second.helper"]);
}

#[cfg(unix)]
#[test]
fn a_file_alias_to_the_root_module_never_adds_the_entry_as_its_own_sibling() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    manifest(root, "sample", true);
    let entry = root.join("src/alias.vr");
    let target = root.join("mod.vr");
    fs::write(&target, "fn main() {}\n").unwrap();
    std::os::unix::fs::symlink(target, &entry).unwrap();
    let selected = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(!selected.has_siblings);
    assert_siblings(&entry, &selected, &[]);
}

fn command(root: &Path) -> Command {
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    cmd.env("HOME", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .current_dir(root)
        .args(["run", "--interp"]);
    cmd
}

fn expect_run(result: Output, cached: bool) {
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"selected\n", "{result:?}");
    let stderr = std::str::from_utf8(&result.stderr).unwrap();
    assert_eq!(stderr.contains("(cached VBC)"), cached, "{result:?}");
    assert_eq!(stderr.contains("(interpreter)"), !cached, "{result:?}");
}

#[test]
fn manifest_bytes_and_explicit_overrides_both_control_cache_reuse() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = manifest(root, "sample", true);
    let file = "src/main.vr";
    fs::write(
        root.join(file),
        "unsafe fn gated() {} fn main() { print(\"selected\"); }\n",
    )
    .unwrap();
    let run = || command(root).arg(file).output().unwrap();
    expect_run(run(), false);
    expect_run(run(), true);
    // The effective flags stay identical, so this isolates the TOML digest.
    let original = fs::read_to_string(&path).unwrap();
    fs::write(&path, format!("{original}# changed\n")).unwrap();
    expect_run(run(), false);
    manifest(root, "sample", false);
    let denied = run();
    assert!(
        !denied.status.success() && denied.stdout.is_empty(),
        "{denied:?}"
    );
    assert!(String::from_utf8_lossy(&denied.stderr).contains("unsafe fn gated"));
    let override_run = || {
        command(root)
            .args(["-Z", "safety.unsafe_allowed=true", file])
            .output()
            .unwrap()
    };
    expect_run(override_run(), false);
    expect_run(override_run(), true);
    fs::write(&path, "[cog\n").unwrap();
    let invalid = run();
    assert!(
        !invalid.status.success() && invalid.stdout.is_empty(),
        "{invalid:?}"
    );
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("failed to parse Verum.toml"));
}

#[test]
fn named_stdin_reads_the_manifest_but_not_the_entry_on_disk() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = manifest(root, "sample", true);
    fs::write(root.join("src/buffer.vr"), "fn broken(\n").unwrap();
    let run = || {
        let mut child = command(root)
            .args(["--stdin-filepath", "src/buffer.vr", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"print(\"buffer\");\n")
            .unwrap();
        child.wait_with_output().unwrap()
    };
    let output = run();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"buffer\n");
    fs::write(path, "[cog\n").unwrap();
    let invalid = run();
    assert!(
        !invalid.status.success() && invalid.stdout.is_empty(),
        "{invalid:?}"
    );
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("failed to parse Verum.toml"));
}

#[cfg(unix)]
#[test]
fn file_symlink_tracks_both_invocation_and_declaration_policy() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let owner = root.join("owner");
    let caller = root.join("caller");
    let target = manifest(&owner, "owner", true);
    let policy = manifest(&caller, "caller", true);
    let entry = owner.join("src/main.vr");
    fs::write(&entry, "fn main() { print(\"selected\"); }\n").unwrap();
    std::os::unix::fs::symlink(&entry, caller.join("src/link.vr")).unwrap();
    let run = || command(root).arg("caller/src/link.vr").output().unwrap();
    expect_run(run(), false);
    expect_run(run(), true);
    for path in [target, policy] {
        let text = fs::read_to_string(&path).unwrap();
        fs::write(path, format!("{text}# new revision\n")).unwrap();
        expect_run(run(), false);
        expect_run(run(), true);
    }
}

#[cfg(unix)]
#[test]
fn replacing_the_manifest_between_preflight_and_compile_cannot_poison_replay() {
    use std::os::unix::fs::PermissionsExt;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = manifest(root, "original", true);
    let first = fs::read(&path).unwrap();
    let replacement = manifest(&root.join("replacement"), "changed", true);
    let entry = "src/probe.vr";
    fs::write(root.join(entry), "fn main() { print(\"selected\"); }\n").unwrap();

    // The compiler captures its version stamp after file preparation. The
    // hook replaces the TOML deterministically, without sleeps or polling.
    let tools = root.join("tools");
    fs::create_dir(&tools).unwrap();
    let git = tools.join("git");
    fs::write(&git, "#!/bin/sh\ncp \"$REPLACEMENT\" \"$ACTIVE\"\nexit 1\n").unwrap();
    fs::set_permissions(&git, fs::Permissions::from_mode(0o755)).unwrap();
    let path_var = std::env::var_os("PATH").unwrap_or_default();
    let tools_path =
        std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(&path_var)))
            .unwrap();
    let run = command(root)
        .env("PATH", tools_path)
        .env("REPLACEMENT", &replacement)
        .env("ACTIVE", &path)
        .arg(entry)
        .output()
        .unwrap();
    expect_run(run, false);
    assert_eq!(fs::read(&path).unwrap(), fs::read(&replacement).unwrap());
    fs::write(&path, first).unwrap();
    expect_run(command(root).arg(entry).output().unwrap(), true);
}

#[cfg(unix)]
#[test]
fn named_stdin_resolves_an_absent_file_relative_to_the_physical_parent() {
    use std::os::unix::fs::symlink;
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let physical = root.join("real");
    let owner = manifest(&physical, "owner", true);
    let caller = root.join("caller");
    manifest(&caller, "caller", false);
    fs::create_dir(physical.join("src/nested")).unwrap();
    symlink(physical.join("src/nested"), caller.join("alias")).unwrap();
    let entry = caller.join("alias/../unsaved.vr");
    let canonical = physical
        .join("src")
        .canonicalize()
        .unwrap()
        .join("unsaved.vr");
    assert_eq!(Session::entry_path_identity(&entry).unwrap(), canonical);
    let project = CompilationPipeline::script_project_inputs(&entry).unwrap();
    let mut identities = project.manifest_identities();
    assert_eq!(identities.next().unwrap().1, owner.canonicalize().unwrap());
    assert!(identities.next().is_none());

    for route in ["Interpreter", "CachedVbc"] {
        let mut child = command(root)
            .args(["--timings", "--stdin-mode", "source", "--stdin-filepath"])
            .arg(&entry)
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
            .write_all(b"unsafe fn gated() {} fn main() { print(\"selected\"); }\n")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"selected\n", "{output:?}");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(stderr.contains(&format!("Run route {route} ")), "{stderr}");
        assert!(!canonical.exists());
    }
}

#[cfg(unix)]
fn run_named_policy_probe(root: &Path, entry: &Path) -> Output {
    let mut child = command(root)
        .args(["--timings", "--stdin-mode", "source", "--stdin-filepath"])
        .arg(entry)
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
        .write_all(b"unsafe fn gated() {} fn main() { print(\"buffer\"); }\n")
        .unwrap();
    child.wait_with_output().unwrap()
}

#[cfg(unix)]
fn expect_named_policy_probe(root: &Path, entry: &Path, route: &str) {
    let output = run_named_policy_probe(root, entry);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"buffer\n", "{output:?}");
    let stderr = std::str::from_utf8(&output.stderr).unwrap();
    assert!(stderr.contains(&format!("Run route {route} ")), "{stderr}");
}

#[cfg(unix)]
#[test]
fn angle_brackets_do_not_turn_a_file_or_named_buffer_into_an_anonymous_entry() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let caller = root.join("caller");
    let owner = root.join("owner");
    let policy = manifest(&caller, "caller", true).canonicalize().unwrap();
    let project = manifest(&owner, "owner", true).canonicalize().unwrap();
    let disk = owner.join("src/main.vr");
    fs::write(&disk, "fn main() { print(\"selected\"); }\n").unwrap();
    let entry = caller.join("src/<probe>");
    std::os::unix::fs::symlink(&disk, &entry).unwrap();

    let inputs = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(!inputs.is_virtual());
    assert!(
        inputs
            .manifest_identities()
            .map(|(role, path, _)| (role, path))
            .eq([("policy", policy.as_path()), ("project", project.as_path()),])
    );
    let run = || command(root).arg(&entry).output().unwrap();
    expect_run(run(), false);
    expect_run(run(), true);
    // A comment changes the manifest digest but leaves all flags alone.
    let text = fs::read_to_string(&policy).unwrap();
    fs::write(&policy, format!("{text}# new revision\n")).unwrap();
    expect_run(run(), false);

    expect_named_policy_probe(root, &entry, "Interpreter");
    expect_named_policy_probe(root, &entry, "CachedVbc");
    manifest(&caller, "caller", false);
    let denied = run_named_policy_probe(root, &entry);
    assert!(
        !denied.status.success() && denied.stdout.is_empty(),
        "{denied:?}"
    );
    assert!(
        String::from_utf8_lossy(&denied.stderr).contains("unsafe fn gated"),
        "{denied:?}"
    );
}

#[cfg(unix)]
#[test]
fn an_alias_between_directories_keeps_the_shared_manifest_after_removal() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let path = manifest(root, "original", true).canonicalize().unwrap();
    fs::create_dir(root.join("src/one")).unwrap();
    fs::create_dir(root.join("src/two")).unwrap();
    fs::write(root.join("src/helper.vr"), "fn helper() {}\n").unwrap();
    let target = root.join("src/two/main.vr");
    fs::write(&target, "fn main() {}\n").unwrap();
    let entry = root.join("src/one/link.vr");
    std::os::unix::fs::symlink(&target, &entry).unwrap();
    let canonical = entry.canonicalize().unwrap();
    let baseline = CompilationPipeline::script_project_inputs(&entry).unwrap();
    let location = CompilationPipeline::project_location(&entry, &canonical).unwrap();
    let policy = fs::read_to_string(location.policy_manifest().unwrap()).unwrap();

    // Remove it before the first declaration query. Re-walking the target's
    // ancestors here would split one package into two different snapshots.
    fs::remove_file(&path).unwrap();
    assert_eq!(location.declaration_manifest(), Some(path.as_path()));
    let prepared = location.script_inputs(Some(&policy)).unwrap();
    assert!(
        prepared
            .manifest_identities()
            .eq(baseline.manifest_identities())
    );
    assert!(
        prepared
            .manifest_identities()
            .map(|(role, p, _)| (role, p))
            .eq([("project", path.as_path())])
    );
    assert_eq!(prepared.membership, baseline.membership);
    assert_siblings(&entry, &prepared, &["original.helper"]);
    let fresh = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(fresh.manifest_identities().next().is_none());
    assert_siblings(&entry, &fresh, &[]);
}

#[cfg(unix)]
#[test]
fn named_stdin_resolves_missing_directories_below_a_symlink_before_selecting_policy() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let caller = root.join("caller");
    let owner = root.join("owner");
    manifest(&caller, "caller", false);
    let project = manifest(&owner, "owner", true).canonicalize().unwrap();
    std::os::unix::fs::symlink(owner.join("src"), caller.join("src/alias")).unwrap();
    let entry = caller.join("src/alias/not-created/nested/unsaved.vr");
    let physical = owner.join("src").canonicalize().unwrap();
    let missing = physical.join("not-created");
    assert_eq!(
        Session::entry_path_identity(&entry).unwrap(),
        missing.join("nested/unsaved.vr")
    );
    let inputs = CompilationPipeline::script_project_inputs(&entry).unwrap();
    assert!(
        inputs
            .manifest_identities()
            .map(|(role, path, _)| (role, path))
            .eq([("project", project.as_path())])
    );
    for route in ["Interpreter", "CachedVbc"] {
        expect_named_policy_probe(root, &entry, route);
        assert!(!missing.exists());
    }
    // Neither a dangling link nor a missing component followed by ".."
    // has an unambiguous physical parent.
    std::os::unix::fs::symlink(owner.join("absent"), caller.join("src/dangling")).unwrap();
    for ambiguous in [
        "src/dangling/unsaved.vr",
        "src/alias/not-created/../unsaved.vr",
    ] {
        let path = caller.join(ambiguous);
        assert!(Session::entry_path_identity(&path).is_err(), "{path:?}");
        assert!(
            CompilationPipeline::script_project_inputs(&path).is_err(),
            "{path:?}"
        );
    }
}

#[cfg(unix)]
#[test]
fn anonymous_labels_do_not_follow_dangling_links_but_named_stdin_rejects_them() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    for label in ["<eval>", "<stdin>"] {
        std::os::unix::fs::symlink("absent", root.join(label)).unwrap();
    }
    let eval = command(root)
        .args(["-e", "print(\"eval\");"])
        .output()
        .unwrap();
    assert!(eval.status.success(), "{eval:?}");
    assert_eq!(eval.stdout, b"eval\n");
    let mut child = command(root)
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
        .write_all(b"print(\"stdin\");\n")
        .unwrap();
    let stdin = child.wait_with_output().unwrap();
    assert!(stdin.status.success(), "{stdin:?}");
    assert_eq!(stdin.stdout, b"stdin\n");
    for output in [&eval, &stdin] {
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!stderr.contains("Error loading imported modules"), "{stderr}");
    }
    let named = run_named_policy_probe(root, Path::new("<stdin>"));
    assert!(!named.status.success(), "{named:?}");
    assert!(named.stdout.is_empty(), "{named:?}");
}

#[test]
fn archived_mounts_do_not_require_a_materialized_buffer_directory() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let source = b"mount core.context.standard.{Config};\n\
        fn first() -> Bool using [Config] { Config.has(\"key\") }\n\
        fn main() { print(\"checked\"); }\n";
    for named in [false, true] {
        let mut run = command(root);
        if named {
            run.args(["--stdin-mode", "source", "--stdin-filepath", "new/sub/buffer.vr"]);
        }
        let mut child = run
            .arg("-")
            .env("RUST_LOG", "warn")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(source).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"checked\n");
        let stderr = std::str::from_utf8(&output.stderr).unwrap();
        assert!(!stderr.contains("Error loading imported modules"), "{stderr}");
        assert!(!root.join("new").exists());
    }
}

#[test]
fn standalone_mounts_stop_at_a_non_owning_package_below_an_outer_src() {
    let temp = tempfile::tempdir().unwrap();
    let outer = temp.path().join("src");
    let package = outer.join("package");
    manifest(&package, "unrelated", false);
    let nested = package.join("examples/nested");
    fs::create_dir_all(&nested).unwrap();
    for (dir, value) in [(&outer, 9), (&nested, 42)] {
        fs::write(
            dir.join("helper.vr"),
            format!("module helper;\npublic fn answer() -> Int {{ {value} }}\n"),
        )
        .unwrap();
    }
    let entry = nested.join("main.vr");
    fs::write(
        &entry,
        "mount helper.{answer};\nfn main() { print(answer()); }\n",
    )
    .unwrap();
    let location =
        CompilationPipeline::project_location(&entry, &entry.canonicalize().unwrap()).unwrap();
    assert_eq!(
        location.lookup_boundary(),
        Some(package.canonicalize().unwrap().as_path())
    );
    assert!(location.policy_manifest().is_none());
    assert!(location.declaration_manifest().is_none());
    for _ in 0..2 {
        let result = command(&nested).arg("main.vr").output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, b"42\n", "{result:?}");
    }
}
