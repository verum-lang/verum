//! Check real provider dispatch on both sides of the script cache boundary.
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const PROGRAM: &str = r#"mount core.context.standard.{Config};
type Settings is { enabled: Bool };
implement Settings {
    fn get(&self, key: Text) -> Maybe<Text> { Maybe.None }
    fn get_int(&self, key: Text) -> Maybe<Int> { Maybe.None }
    fn get_bool(&self, key: Text) -> Maybe<Bool> { Maybe.Some(self.enabled) }
    fn get_or(&self, key: Text, fallback: Text) -> Text { fallback }
    fn has(&self, key: Text) -> Bool { self.enabled && key == "key" }
}
fn first() -> Bool using [Config as settings] { settings.has("key") }
fn main() {
    provide Config = Settings { enabled: true };
    print(first());
    provide Config = Settings { enabled: false } in { print(first()); }
    print(first());
}
"#;

fn run(root: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root)
        .env("HOME", root)
        .env("USERPROFILE", root)
        .env("XDG_CACHE_HOME", root.join("cache"))
        .env("NO_COLOR", "1")
        .env("RUST_LOG", "warn")
        .env_remove("VERUM_STDLIB_PATH")
        .env_remove("VERUM_CORE_DIR")
        .args(["run", "--interp", "--timings", "fixture.vr"])
        .output()
        .unwrap()
}

#[test]
fn nested_providers_restore_the_outer_binding_on_compile_and_replay() {
    let home = tempfile::tempdir().unwrap();
    let root = home.path();
    for (binding, receiver) in [
        ("Config", "Config"),
        ("Config as settings", "settings"),
        ("settings:Config", "settings"),
    ] {
        let source = PROGRAM
            .replace("Config as settings", binding)
            .replace("settings.has", &format!("{receiver}.has"));
        fs::write(root.join("fixture.vr"), source).unwrap();
        for route in ["Interpreter", "CachedVbc"] {
            let output = run(root);
            assert!(output.status.success(), "{binding}: {output:?}");
            assert_eq!(
                output.stdout, b"true\nfalse\ntrue\n",
                "{binding}: {output:?}"
            );
            let stderr = std::str::from_utf8(&output.stderr).unwrap();
            assert!(stderr.contains(&format!("Run route {route} ")), "{stderr}");
            assert!(!stderr.contains("never used"), "{stderr}");
        }
    }
}

#[test]
fn invalid_edits_reject_before_codegen_or_cached_dispatch() {
    let home = tempfile::tempdir().unwrap();
    let root = home.path();
    let file = root.join("fixture.vr");
    fs::write(&file, PROGRAM).unwrap();
    let good = run(root);
    assert!(good.status.success(), "{good:?}");
    assert_eq!(good.stdout, b"true\nfalse\ntrue\n");
    for (prefix, diagnostic) in [
        ("", "E605"),
        ("mount core.context.standard.{Config};", "E613"),
    ] {
        fs::write(
            &file,
            format!("{prefix}\nfn main() {{ print(Config.has(\"key\")); }}\n"),
        )
        .unwrap();
        let bad = run(root);
        assert_eq!(bad.status.code(), Some(101), "{bad:?}");
        assert!(bad.stdout.is_empty(), "{bad:?}");
        let stderr = std::str::from_utf8(&bad.stderr).unwrap();
        assert!(stderr.contains(&format!("error<{diagnostic}>")), "{stderr}");
        assert!(
            stderr
                .trim_end()
                .ends_with("error: compilation failed with 1 error"),
            "{stderr}"
        );
        assert!(!stderr.contains("internal compiler error"), "{stderr}");
    }
}
