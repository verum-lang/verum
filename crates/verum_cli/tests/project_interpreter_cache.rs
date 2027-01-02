//! Project cache admission through the installed CLI. Each run is a fresh process.
use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::TempDir;

const COLD: &str = "ProjectInterpreter";
const HIT: &str = "ProjectCachedVbc";
const MANIFEST: &str = "[cog]\nname = \"calibration\"\nversion = \"0.1.0\"\n\
                        [language]\nprofile = \"application\"\n[dependencies]\nstdlib = \"0.1\"\n";
const ENTRY: &str = "mount calibration.sensor0.{reading0};\nfn main() { print(reading0(5)); }\n";
const SENSOR: &str = "public fn reading0(sample: Int) -> Int { sample * 13 + 29 }\n";

fn project() -> TempDir {
    project_with_manifest("Verum.toml")
}

fn project_with_manifest(name: &str) -> TempDir {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    fs::create_dir(root.join("home")).unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join(name), MANIFEST).unwrap();
    fs::write(root.join("src/main.vr"), ENTRY).unwrap();
    fs::write(root.join("src/sensor0.vr"), SENSOR).unwrap();
    temp
}

fn command(root: &Path) -> Command {
    let home = root.join("home");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_verum"));
    for (name, _) in std::env::vars_os() {
        if name
            .to_string_lossy()
            .to_ascii_uppercase()
            .starts_with("VERUM_")
        {
            cmd.env_remove(name);
        }
    }
    cmd.current_dir(root)
        .env("HOME", &home)
        .env("USERPROFILE", &home)
        .env("XDG_CACHE_HOME", home.join(".cache"))
        .env("NO_COLOR", "1")
        .args(["run", "--interp", "--timings"]);
    cmd
}

fn run(root: &Path) -> Output {
    command(root).arg(".").output().unwrap()
}

fn expect(out: &Output, route: &str, stdout: &[u8]) {
    expect_exit(out, route, stdout, 0);
}

fn expect_exit(out: &Output, route: &str, stdout: &[u8], code: i32) {
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(code), "{out:?}");
    assert_eq!(out.stdout, stdout, "{out:?}");
    let mut routes = stderr
        .lines()
        .filter_map(|line| line.trim().strip_prefix("Run route "));
    assert_eq!(
        routes
            .next()
            .and_then(|line| line.split_whitespace().next()),
        Some(route),
        "{stderr}"
    );
    assert_eq!(routes.next(), None, "{stderr}");
}

fn edit_same_size(path: &Path, bytes: &[u8]) {
    let before = path.metadata().unwrap();
    assert_eq!(before.len(), bytes.len() as u64);
    fs::write(path, bytes).unwrap();
    fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(before.modified().unwrap())
        .unwrap();
}

#[test]
fn fresh_project_builds_protocol_dispatch_once() {
    let temp = project();
    let root = temp.path();
    // Use the dyn Widget call from bootstrap_nominal_dependencies with the
    // project's existing calculation, so the result still crosses a module.
    fs::write(
        root.join("src/main.vr"),
        r#"mount calibration.sensor0.{reading0};
type Widget is protocol { fn measure(&self) -> Int { 0 } };
type Paragraph is { width: Int };
implement Widget for Paragraph { fn measure(&self) -> Int { self.width } }
fn render_widget(widget: &(dyn Widget)) -> Int { widget.measure() }
fn main() {
    let p = Paragraph { width: reading0(5) };
    print(render_widget(&p));
}
"#,
    )
    .unwrap();
    // Tracing bypasses the project cache. Count only complete resolver events.
    let out = command(root)
        .env("VERUM_TRACE_PROTOCOL_DISPATCH", "1")
        .arg(".")
        .output()
        .unwrap();
    expect(&out, COLD, b"94\n");
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    let mut events = stderr.lines().filter_map(|line| {
        line.strip_prefix("[protocol-dispatch] resolved ")?
            .strip_suffix(" (tid,method) bindings")
            .map(|count| count.parse::<usize>().unwrap())
    });
    assert!(events.next().is_some_and(|count| count > 0), "{stderr}");
    assert_eq!(events.next(), None, "{stderr}");
}

#[test]
fn replay_tracks_sibling_entry_and_manifest_bytes_even_when_stat_is_unchanged() {
    // On case-insensitive volumes Verum.toml resolves to this lowercase path.
    let temp = project_with_manifest("verum.toml");
    let root = temp.path();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
    edit_same_size(
        &root.join("src/sensor0.vr"),
        SENSOR.replace("29", "30").as_bytes(),
    );
    expect(&run(root), COLD, b"95\n");
    expect(&run(root), HIT, b"95\n");
    edit_same_size(
        &root.join("src/main.vr"),
        ENTRY.replace("(5)", "(6)").as_bytes(),
    );
    expect(&run(root), COLD, b"108\n");
    edit_same_size(
        &root.join("verum.toml"),
        MANIFEST.replace("0.1.0", "0.1.1").as_bytes(),
    );
    expect(&run(root), COLD, b"108\n");
    expect(&run(root), HIT, b"108\n");
}

#[cfg(unix)]
#[test]
fn redirected_manifest_excludes_the_project_from_replay() {
    let temp = project();
    let root = temp.path();
    let manifest = root.join("Verum.toml");
    let redirected = root.join("policy.toml");
    fs::rename(&manifest, &redirected).unwrap();
    std::os::unix::fs::symlink(&redirected, &manifest).unwrap();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), COLD, b"94\n");
}

#[test]
fn every_sibling_is_checked_even_if_main_does_not_import_it() {
    let temp = project();
    let root = temp.path();
    let first = root.join("src/first.vr");
    let second = root.join("src/second.vr");
    fs::write(&first, "public fn first_reading() -> Int { 1 }\n").unwrap();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
    fs::write(
        &second,
        "public type Measured is Int where missing_threshold > 0;\n",
    )
    .unwrap();
    let failed = run(root);
    let stderr = std::str::from_utf8(&failed.stderr).unwrap();
    assert!(
        !failed.status.success() && failed.stdout.is_empty(),
        "{failed:?}"
    );
    assert!(
        stderr.contains("error<E100>") && stderr.contains("missing_threshold"),
        "{stderr}"
    );
    assert!(!stderr.contains("Run route "), "{stderr}");
    assert!(!stderr.contains("Baseline JIT "), "{stderr}");
    fs::write(&second, "public fn second_reading() -> Int { 2 }\n").unwrap();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
    // Remove a different module so the original cache key cannot apply.
    fs::remove_file(first).unwrap();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
}

#[test]
fn project_and_explicit_file_caches_are_disjoint_and_unknown_overrides_bypass_replay() {
    let temp = project();
    let root = temp.path();
    let file = || command(root).arg("src/main.vr").output().unwrap();
    expect(&file(), "Interpreter", b"94\n");
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
    let bypass = command(root)
        .env("VERUM_NO_LET_PATTERN_CHECK", "1")
        .arg(".")
        .output()
        .unwrap();
    expect(&bypass, COLD, b"94\n");
    expect(&file(), "CachedVbc", b"94\n");
    expect(&run(root), HIT, b"94\n");
}

#[test]
fn successful_runs_do_not_hide_warnings_on_repeat() {
    let temp = project();
    let root = temp.path();
    fs::write(
        root.join("src/notice.vr"),
        "public module missing_sensor;\n",
    )
    .unwrap();
    for _ in 0..2 {
        let out = run(root);
        expect(&out, COLD, b"94\n");
        let stderr = std::str::from_utf8(&out.stderr).unwrap();
        assert!(
            stderr.contains("forward-declared") && stderr.contains("missing_sensor"),
            "{stderr}"
        );
    }
}

#[test]
fn empty_directory_overlapping_an_inline_module_invalidates_replay() {
    // Both probes belong to notice.vr. Only the empty leaf directory changes,
    // leaving the source file paths and all of their bytes untouched.
    for parent in ["src", "src/notice"] {
        let temp = project();
        let root = temp.path();
        fs::write(
            root.join("src/notice.vr"),
            "public module tools { public fn lookup() -> Int { 1 } }\n",
        )
        .unwrap();
        fs::create_dir_all(root.join(parent)).unwrap();
        expect(&run(root), COLD, b"94\n");
        expect(&run(root), HIT, b"94\n");

        fs::create_dir(root.join(parent).join("tools")).unwrap();
        let out = run(root);
        expect(&out, COLD, b"94\n");
        let stderr = std::str::from_utf8(&out.stderr).unwrap();
        assert!(
            stderr.contains("warning<E_MODULE_INLINE_FILESYSTEM_OVERLAP>")
                && stderr.contains("notice.vr")
                && stderr.contains("module tools"),
            "{parent}: {stderr}"
        );
    }
}

#[cfg(unix)]
#[test]
fn mounted_alias_excludes_replay_and_removal_fails_even_when_the_target_remains() {
    let temp = project();
    let root = temp.path();
    let alias = root.join("src/alias.vr");
    std::os::unix::fs::symlink("sensor0.vr", &alias).unwrap();
    fs::write(
        root.join("src/main.vr"),
        "mount alias.{reading0};\nfn main() { print(reading0(5)); }\n",
    )
    .unwrap();
    for _ in 0..2 {
        let out = run(root);
        expect(&out, COLD, b"94\n");
        let stderr = std::str::from_utf8(&out.stderr).unwrap();
        assert!(
            stderr.contains("[mount-fallback]") && stderr.contains("alias.reading0"),
            "{stderr}"
        );
    }

    fs::remove_file(alias).unwrap();
    let out = run(root);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    assert!(
        stderr.contains("error<E402>") && stderr.contains("module `alias` not found"),
        "{stderr}"
    );
    assert!(!stderr.contains("Run route "), "{stderr}");
}

#[cfg(unix)]
#[test]
fn a_new_higher_priority_mount_path_invalidates_a_cached_directory_module() {
    let temp = project();
    let root = temp.path();
    let src = root.join("src");
    fs::create_dir(src.join("sensor0")).unwrap();
    fs::rename(src.join("sensor0.vr"), src.join("sensor0/mod.vr")).unwrap();
    fs::write(src.join("extra.vr"), "public fn lookup() -> Int { 1 }\n").unwrap();
    fs::write(
        src.join("main.vr"),
        "mount sensor0.{reading0};\nfn main() { print(reading0(5)); }\n",
    )
    .unwrap();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");

    // File lookup now succeeds before sensor0/mod.vr. All regular project
    // files still have their previous paths and content, including mod.vr.
    std::os::unix::fs::symlink("extra.vr", src.join("sensor0.vr")).unwrap();
    let out = run(root);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    let stderr = std::str::from_utf8(&out.stderr).unwrap();
    assert!(
        stderr.contains("error<E401>")
            && stderr.contains("cannot find `reading0` in module `sensor0`"),
        "{stderr}"
    );
    assert!(!stderr.contains("Run route "), "{stderr}");
}

#[test]
fn cached_project_receives_current_arguments_and_propagates_the_program_exit_code() {
    let temp = project();
    let root = temp.path();
    fs::write(
        root.join("src/main.vr"),
        "fn main(words: List<Text>) -> Int { print(words[0]); 7 }\n",
    )
    .unwrap();
    // A guest exit code is independent of VM failure. The hit must report
    // this invocation's policy even though the VBC came from a disabled run.
    for (word, route, enabled, policy) in [
        ("hi1", COLD, "0", "Disabled"),
        ("hi2", HIT, "1", "AllowNative"),
    ] {
        let out = command(root)
            .env("VERUM_BASELINE_JIT", enabled)
            .args([".", "--", word])
            .output()
            .unwrap();
        expect_exit(&out, route, format!("{word}\n").as_bytes(), 7);
        let stderr = std::str::from_utf8(&out.stderr).unwrap();
        let mut reports = stderr
            .lines()
            .filter_map(|s| s.trim_start().strip_prefix("Baseline JIT "));
        let json = reports.next().unwrap_or_else(|| panic!("{stderr}"));
        assert_eq!(reports.next(), None, "{stderr}");
        let report: serde_json::Value = serde_json::from_str(json).unwrap();
        assert_eq!(report["policy"], policy, "{stderr}");
        assert_eq!(report["run_ok"], true, "{stderr}");
    }
}

// On Windows dirs::home_dir uses the user's known folder, not our HOME.
// Only mutate a payload located in the isolated test directory.
#[cfg(unix)]
#[test]
fn damaged_payload_is_replaced_before_the_next_hit() {
    let temp = project();
    let root = temp.path();
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
    let mut entries = fs::read_dir(root.join("home/.verum/script-cache"))
        .unwrap()
        .map(|d| d.unwrap().path().join("cog.vbc"))
        .filter(|path| path.is_file());
    let payload = entries.next().expect("no project bytecode published");
    assert!(entries.next().is_none());
    let mut bytes = fs::read(&payload).unwrap();
    bytes[0] ^= 1;
    edit_same_size(&payload, &bytes);
    expect(&run(root), COLD, b"94\n");
    expect(&run(root), HIT, b"94\n");
}

// T6538. Project keys include path identity, but independent builds of this
// source roster must assign the same nominal IDs and publish identical VBC.
#[test]
fn project_type_ids_follow_module_keys_then_source_order() {
    use verum_cli::script::cache::ScriptCache;
    use verum_vbc::interpreter::InterpreterImage;

    let publish = |reverse: bool| {
        let temp = project();
        let root = temp.path();
        let mut siblings = [
            (
                "alpha.vr",
                "public type ZedUnit is ();\npublic type AshUnit is ();\n",
            ),
            ("delta.vr", "public type DewUnit is ();\n"),
            ("gamma.vr", "public type GemUnit is ();\n"),
            ("zebra.vr", "public type InkUnit is ();\n"),
        ];
        if reverse {
            siblings.reverse();
        }
        for (file, source) in siblings {
            fs::write(root.join("src").join(file), source).unwrap();
        }

        expect(&run(root), COLD, b"94\n");
        expect(&run(root), HIT, b"94\n");
        let cache = ScriptCache::at(root.join("home/.verum/script-cache")).unwrap();
        let entries = cache.list().unwrap();
        assert_eq!(entries.len(), 1);
        let bytes = cache.lookup(entries[0].0).unwrap().unwrap().vbc;
        let image = InterpreterImage::decode_cache(&bytes).unwrap();
        let module = image.module();
        let ids = [
            ("calibration.alpha", "ZedUnit"),
            ("calibration.alpha", "AshUnit"),
            ("calibration.delta", "DewUnit"),
            ("calibration.gamma", "GemUnit"),
            ("calibration.zebra", "InkUnit"),
        ]
        .map(|(owner, name)| {
            let mut rows = module.types.iter().filter(|ty| {
                module.get_string(ty.name) == Some(name)
                    && ty.origin_module.and_then(|id| module.get_string(id)) == Some(owner)
            });
            let id = rows
                .next()
                .unwrap_or_else(|| panic!("missing {owner}.{name}"))
                .id;
            assert!(rows.next().is_none(), "duplicate {owner}.{name}");
            id.0
        });
        assert!(ids.windows(2).all(|pair| pair[0] < pair[1]), "{ids:?}");
        bytes
    };

    let first = publish(false);
    let second = publish(true);
    assert!(
        first == second,
        "project bytecode changed across fresh homes"
    );
}
