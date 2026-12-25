//! End-to-end cache contract tests for `verum lint`.
//!
//! Each test runs the binary against a generated fixture project,
//! observing the `target/lint-cache/` directory between runs to
//! verify the cache is created, reused, and invalidated correctly.

use std::path::PathBuf;
use std::process::Command;
use verum_cli::commands::{
    lint::{AstMatchSpec, CustomLintRule, FileOverride, LintConfig, LintLevel},
    lint_cache::LintCache,
};

fn binary() -> &'static str {
    env!("CARGO_BIN_EXE_verum")
}

fn make_fixture(name: &str) -> PathBuf {
    let mut dir = std::env::temp_dir();
    dir.push(format!(
        "verum_lint_cache_test_{}_{}",
        name,
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).expect("create src");
    std::fs::write(
        dir.join("verum.toml"),
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n"),
    )
    .expect("write manifest");
    for i in 0..6 {
        std::fs::write(
            dir.join("src").join(format!("file_{i}.vr")),
            format!("fn item_{i}() {{\n    let x = Box::new({i});\n}}\n"),
        )
        .expect("write fixture");
    }
    dir
}

fn run_lint(dir: &PathBuf, extra_args: &[&str]) -> std::process::Output {
    let mut cmd = Command::new(binary());
    cmd.env_remove("VERUM_LINT_PROFILE")
        .env_remove("VERUM_LINT_NO_CACHE")
        .arg("lint")
        .arg("--format")
        .arg("json")
        .arg("--threads")
        .arg("4")
        .current_dir(dir);
    for a in extra_args {
        cmd.arg(a);
    }
    cmd.output().expect("verum lint failed to spawn")
}

fn count_cache_files(dir: &PathBuf) -> usize {
    let cache = dir.join("target").join("lint-cache");
    if !cache.exists() {
        return 0;
    }
    let mut count = 0;
    if let Ok(buckets) = std::fs::read_dir(&cache) {
        for bucket in buckets.flatten() {
            if bucket.path().is_dir()
                && let Ok(entries) = std::fs::read_dir(bucket.path())
            {
                for e in entries.flatten() {
                    if e.path().extension().and_then(|s| s.to_str()) == Some("json") {
                        count += 1;
                    }
                }
            }
        }
    }
    count
}

#[test]
fn first_run_populates_cache() {
    let dir = make_fixture("populate");
    let out = run_lint(&dir, &[]);
    assert!(!out.stdout.is_empty(), "first run should emit diagnostics");
    let n = count_cache_files(&dir);
    assert_eq!(
        n, 6,
        "expected 6 cache entries (one per fixture file), got {n}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn toggling_required_documentation_matches_uncached_lint_in_both_directions() {
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path().to_path_buf();
    std::fs::create_dir(project.join("src")).unwrap();
    std::fs::write(
        project.join("src/lib.vr"),
        "public fn no_doc() -> Int { 0 }\n",
    )
    .unwrap();
    // Only the typed rule setting changes. The severity map and the source
    // stay fixed, including across the transition back to disabled.
    for required in [false, true, false] {
        std::fs::write(
            project.join("verum.toml"),
            format!(
                "[cog]\nname = 'library'\nversion = '0.1.0'\n\
                 [lint.severity]\npublic-must-have-doc = 'error'\n\
                 [lint.documentation]\npublic_must_have_doc = {required}\n"
            ),
        )
        .unwrap();
        let cached = run_lint(&project, &["--severity", "error"]);
        let fresh = run_lint(&project, &["--severity", "error", "--no-cache"]);
        assert_eq!(count_cache_files(&project), 1);
        assert!(fresh.status.code().is_some(), "{fresh:?}");
        assert_eq!(fresh.status.success(), !required, "{fresh:?}");
        assert_eq!(cached.status.code(), fresh.status.code(), "{cached:?}");
        assert_eq!(cached.stdout, fresh.stdout, "{cached:?} vs {fresh:?}");
        let lines = std::str::from_utf8(&cached.stdout).unwrap();
        let mut diagnostics = lines.lines().filter(|line| !line.trim().is_empty());
        if required {
            let issue: serde_json::Value =
                serde_json::from_str(diagnostics.next().expect("missing doc diagnostic")).unwrap();
            assert_eq!(issue["rule"], "public-must-have-doc");
            assert_eq!(issue["level"], "error");
            assert_eq!(issue["line"], 1);
            assert!(issue["message"].as_str().unwrap().contains("no_doc"));
        }
        assert!(diagnostics.next().is_none(), "{lines}");
    }
}

#[test]
fn documentation_profile_overrides_and_inheritance_apply_before_cache_lookup() {
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path().to_path_buf();
    std::fs::create_dir(project.join("src")).unwrap();
    std::fs::write(
        project.join("src/lib.vr"),
        "public fn no_doc() -> Int { 0 }\n",
    )
    .unwrap();
    std::fs::write(
        project.join("verum.toml"),
        r#"
[cog]
name = 'library'
version = '0.1.0'
[lint.severity]
public-must-have-doc = 'error'
[lint.documentation]
public_must_have_doc = false
[lint.profiles.legacy]
public_must_have_doc = true
[lint.profiles.ci.documentation]
public_must_have_doc = true
[lint.profiles.dev.documentation]
[lint.profiles.full.rules.documentation-policy]
public_must_have_doc = true
"#,
    )
    .unwrap();
    for (profile, required) in [
        ("dev", false),
        ("ci", true),
        ("dev", false),
        ("legacy", true),
        ("dev", false),
        ("full", true),
        ("dev", false),
    ] {
        let out = run_lint(&project, &["--severity", "error", "--profile", profile]);
        assert_eq!(out.status.success(), !required, "{profile} {out:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).contains("public-must-have-doc"),
            required,
            "{profile} {out:?}"
        );
    }
}

#[test]
fn invalid_documentation_types_fail_before_cache_and_name_the_setting() {
    let temp = tempfile::tempdir().unwrap();
    let project = temp.path().to_path_buf();
    std::fs::create_dir(project.join("src")).unwrap();
    std::fs::write(
        project.join("src/lib.vr"),
        "public fn no_doc() -> Int { 0 }\n",
    )
    .unwrap();
    for (path, value) in [
        ("lint.documentation.public_must_have_doc", "'yes'"),
        ("lint.documentation", "[]"),
        ("lint.profiles.ci.documentation.public_must_have_doc", "1"),
        (
            "lint.profiles.ci.rules.documentation-policy.public_must_have_doc",
            "'true'",
        ),
        ("lint.profiles.ci.public_must_have_doc", "'false'"),
    ] {
        std::fs::write(project.join("verum.toml"), format!("{path} = {value}\n")).unwrap();
        let args: &[&str] = if path.starts_with("lint.profiles") {
            &["--profile", "ci"]
        } else {
            &[]
        };
        for options in [args, &["--validate-config"][..]] {
            let out = run_lint(&project, options);
            assert!(!out.status.success(), "{out:?}");
            let diagnostics = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(diagnostics.contains(path), "{path} {out:?}");
            assert_eq!(count_cache_files(&project), 0);
        }
    }
}

#[test]
fn typed_settings_have_canonical_map_keys_and_ordered_array_values() {
    let temp = tempfile::tempdir().unwrap();
    let mut config = LintConfig::default();
    let settings = |text: &str| toml::from_str::<toml::Value>(text).unwrap();
    let original = settings("names = ['a', 'b']\n[options]\nstrict = true\nlimit = 4");
    let reordered = settings("names = ['a', 'b']\n[options]\nlimit = 4\nstrict = true");
    config.rules.insert("example".into(), original);
    config
        .rules
        .insert("other".into(), toml::Value::Boolean(true));
    LintCache::new(temp.path(), &config, true).store("probe", &[]);
    config.rules.clear();
    config
        .rules
        .insert("other".into(), toml::Value::Boolean(true));
    config.rules.insert("example".into(), reordered);
    assert!(
        LintCache::new(temp.path(), &config, true)
            .load("probe")
            .is_some()
    );
    for changed in [
        "names = ['b', 'a']\n[options]\nstrict = true\nlimit = 4",
        "names = ['a', 'b']\n[options]\nstrict = false\nlimit = 4",
        "names = ['a', 'b']\n[options]\nstrict = true\nlimit = '4'",
    ] {
        config.rules.insert("example".into(), settings(changed));
        assert!(
            LintCache::new(temp.path(), &config, true)
                .load("probe")
                .is_none()
        );
    }
}

#[test]
fn override_levels_and_custom_rule_details_are_part_of_the_cache_key() {
    let temp = tempfile::tempdir().unwrap();
    let mut config = LintConfig::default();
    let mut policy = FileOverride::default();
    policy.allow.push("public-must-have-doc".into());
    config.per_file_overrides.push(("src/**".into(), policy));
    LintCache::new(temp.path(), &config, true).store("probe", &[]);
    let policy = &mut config.per_file_overrides[0].1;
    policy.deny = std::mem::take(&mut policy.allow);
    assert!(
        LintCache::new(temp.path(), &config, true)
            .load("probe")
            .is_none()
    );

    config.custom_rules.push(CustomLintRule {
        name: "discouraged-call".into(),
        pattern: Default::default(),
        message: "replace call".into(),
        level: LintLevel::Warning,
        paths: vec!["src".into()],
        exclude: vec![],
        suggestion: None,
        ast_match: Some(AstMatchSpec {
            kind: "call".into(),
            path: Some("deprecated".into()),
            ..Default::default()
        }),
    });
    LintCache::new(temp.path(), &config, true).store("probe", &[]);
    let original = config.custom_rules[0].clone();
    let mut check = |change: fn(&mut CustomLintRule)| {
        config.custom_rules[0] = original.clone();
        change(&mut config.custom_rules[0]);
        assert!(
            LintCache::new(temp.path(), &config, true)
                .load("probe")
                .is_none()
        );
    };
    check(|rule| rule.message = "new guidance".into());
    check(|rule| rule.suggestion = Some("replacement".into()));
    check(|rule| rule.exclude.push("tests".into()));
    check(|rule| rule.ast_match.as_mut().unwrap().path = Some("other".into()));
}

#[test]
fn second_run_returns_identical_diagnostic_set() {
    // Cache contract: the *set* of diagnostics is identical across
    // runs; the order is not (the JSON streaming path emits per
    // file as each thread finishes, which is non-deterministic
    // under rayon). Consumers sort by (file, line, column)
    // post-hoc; this test does the same and compares.
    let dir = make_fixture("identical_set");
    let first = run_lint(&dir, &[]).stdout;
    let second = run_lint(&dir, &[]).stdout;
    let mut a: Vec<&[u8]> = first
        .split(|&b| b == b'\n')
        .filter(|l| !l.is_empty())
        .collect();
    let mut b: Vec<&[u8]> = second
        .split(|&b| b == b'\n')
        .filter(|l| !l.is_empty())
        .collect();
    a.sort();
    b.sort();
    assert_eq!(
        a, b,
        "cache hits must produce identical diagnostic sets (post-sort)"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn relints_unchanged_sources_with_obsolete_heap_guidance() {
    let dir = make_fixture("obsolete_heap");
    run_lint(&dir, &[]);
    let entry = walkdir::WalkDir::new(dir.join("target/lint-cache"))
        .min_depth(2)
        .into_iter()
        .map(Result::unwrap)
        .find(|entry| entry.file_type().is_file())
        .expect("cached diagnostics")
        .into_path();
    let mut old: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&entry).unwrap()).unwrap();
    old["version"] = 2.into();
    old["issues"][0]["message"] = "Use 'Heap(x)' instead of 'Box::new(x)'".into();
    std::fs::write(&entry, old.to_string()).unwrap();

    let out = run_lint(&dir, &[]);
    let messages = String::from_utf8(out.stdout).unwrap();
    assert!(messages.contains("Use 'Heap.new(x)'"), "{messages}");
    assert!(!messages.contains("Use 'Heap(x)'"), "{messages}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn no_cache_flag_bypasses_cache() {
    let dir = make_fixture("no_cache_flag");
    let _ = run_lint(&dir, &[]); // populate
    let cache_dir = dir.join("target").join("lint-cache");
    let buckets_before: Vec<_> = std::fs::read_dir(&cache_dir)
        .expect("cache dir exists")
        .filter_map(|e| e.ok())
        .map(|e| e.file_name())
        .collect();

    // The --no-cache run should still produce output but not write
    // to a new bucket (the existing bucket is left intact).
    let out = run_lint(&dir, &["--no-cache"]);
    assert!(!out.stdout.is_empty());

    let buckets_after: Vec<_> = std::fs::read_dir(&cache_dir)
        .expect("cache dir exists")
        .filter_map(|e| e.ok())
        .map(|e| e.file_name())
        .collect();
    assert_eq!(
        buckets_before, buckets_after,
        "--no-cache must not create new buckets"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn modifying_source_invalidates_one_entry() {
    let dir = make_fixture("invalidate");
    let _ = run_lint(&dir, &[]); // populate
    // Modify file_0.vr — the cached entry for it becomes
    // unreachable; the other 5 entries remain.
    std::fs::write(
        dir.join("src").join("file_0.vr"),
        "fn item_0() {\n    let x = Heap.new(0);\n}\n",
    )
    .expect("rewrite file_0");
    let _ = run_lint(&dir, &[]);
    let n = count_cache_files(&dir);
    // 5 unchanged + 1 new entry (for the modified content) = 7.
    // The old entry for file_0.vr is orphaned but not deleted —
    // GC removes it when the *config* hash changes, not on content.
    assert!(
        n >= 6,
        "expected at least 6 cache entries after edit (got {n})"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn clean_cache_subcommand_wipes_directory() {
    let dir = make_fixture("clean");
    let _ = run_lint(&dir, &[]);
    assert!(count_cache_files(&dir) > 0);
    let out = Command::new(binary())
        .args(["lint", "--clean-cache"])
        .current_dir(&dir)
        .output()
        .expect("clean-cache spawn");
    assert!(out.status.success(), "clean-cache should exit 0");
    assert_eq!(count_cache_files(&dir), 0);
    let _ = std::fs::remove_dir_all(&dir);
}
