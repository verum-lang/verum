use super::{invoke, project};
use std::fs;

// Each signature type-checks on its own. Only the module-wide context
// validator can see that the same alias refers to two different contexts.
const CONFLICT: &str = r#"
context Alpha {}
context Beta {}
fn one() using [Alpha as shared] {}
fn two() using [Beta as shared] {}
"#;

#[test]
fn conflicting_context_aliases_block_execution_and_cache_publication() {
    for file in ["main.vr", "measurements.vr"] {
        let dir = project(false, false);
        let path = dir.path().join("src").join(file);
        let original = fs::read_to_string(&path).unwrap();
        fs::write(path, format!("{original}{CONFLICT}")).unwrap();

        for args in [
            &["check"][..],
            &["run", "--tier", "interpret"],
            &["run", "--tier", "interpret", "--", "arg"],
            #[cfg(feature = "embedded-aot")]
            &["build", "--release"],
        ] {
            // invoke also checks that a failed run produced no program output.
            let log = invoke(&dir, args, false);
            assert_eq!(log.matches("error<").count(), 1, "{file} {args:?}\n{log}");
            assert!(
                log.contains("error<E612>") && log.contains("shared"),
                "{file} {args:?}\n{log}"
            );
            assert_eq!(
                log.matches("compilation failed with 1 error").count(),
                1,
                "{file} {args:?}\n{log}"
            );
        }
        assert!(!dir.path().join("target/.verum-check-cache/v1.bin").exists());
        let cache = dir.path().join(".verum/script-cache");
        if cache.exists() {
            for item in fs::read_dir(cache).unwrap() {
                assert!(!item.unwrap().path().join("cog.vbc").exists());
            }
        }
    }
}

#[test]
fn context_aliases_can_repeat_for_one_context_or_differ_for_two() {
    let dir = project(false, false);
    let path = dir.path().join("src/main.vr");
    let original = fs::read_to_string(&path).unwrap();
    for replacement in ["Alpha as shared", "Beta as another"] {
        let valid = CONFLICT.replace("Beta as shared", replacement);
        fs::write(&path, format!("{original}{valid}")).unwrap();
        invoke(&dir, &["check"], true);
        let log = invoke(&dir, &["run", "--tier", "interpret"], true);
        assert_eq!(
            log.as_str().lines().filter(|s| *s == "42").count(),
            1,
            "{log}"
        );
    }
}
