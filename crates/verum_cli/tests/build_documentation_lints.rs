//! Exercise the public CLI in both build modes. A successful object emission
//! must not let the same source pass a stricter policy on the next build.
use std::{fs, path::Path, process::Command};
use verum_common::Text;

fn build(root: &Path, input: &str, flags: &[&str], accepted: bool) -> Text {
    let destination = if accepted { "accepted.o" } else { "denied.o" };
    let output = Command::new(env!("CARGO_BIN_EXE_verum"))
        .current_dir(root)
        .env("NO_COLOR", "1")
        .env("XDG_CACHE_HOME", root.join("cache"))
        .args(["build", input, "--emit-obj", "-o", destination])
        .args(flags)
        .output()
        .unwrap();
    let messages = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.code().is_some(), "{output:?}");
    assert_eq!(
        output.status.success(),
        accepted,
        "{input} {flags:?}: {messages}"
    );
    let artifact = root.join(destination);
    if accepted {
        assert!(fs::metadata(artifact).unwrap().len() > 0);
    } else {
        assert!(!artifact.exists(), "{messages}");
    }
    messages.into()
}

#[test]
fn help_lists_the_build_lints_and_distinguishes_public_and_private_exports() {
    for (command, names) in [
        (
            "build",
            &["missing_docs", "missing_param_docs", "doc_integrity"][..],
        ),
        (
            "doc",
            &[
                "--document-private-items",
                "target/doc-private",
                "html|markdown|md|json",
            ][..],
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args([command, "--help"])
            .env("NO_COLOR", "1")
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let help = String::from_utf8_lossy(&output.stdout);
        for &name in names {
            assert!(help.contains(name), "missing {name}: {help}");
        }
    }
}

#[test]
fn reject_unknown_lints_before_resolving_the_path() {
    let dir = tempfile::tempdir().unwrap();
    for flag in ["-A", "-W", "-D", "-F"] {
        let messages = build(dir.path(), "nonexistent.vr", &[flag, "doc_integrty"], false);
        assert!(messages.contains("doc_integrty"), "{messages}");
        assert!(messages.contains(flag), "{messages}");
    }
}

#[test]
fn project_and_file_builds_honor_the_same_documentation_policy() {
    for input in ["single.vr", "app"] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let path = if input == "app" {
            fs::create_dir_all(root.join("app/src")).unwrap();
            fs::write(
                root.join("app/verum.toml"),
                "[cog]\nname = 'app'\nversion = '0.1.0'\n",
            )
            .unwrap();
            root.join("app/src/main.vr")
        } else {
            root.join(input)
        };
        fs::write(
            &path,
            "public fn undocumented() {}\n\
             /// See [removed](#OldName).\n\
             public fn echo(value: Int) -> Int { value }\n\
             fn main() {}\n",
        )
        .unwrap();

        let warnings = build(root, input, &[], true);
        assert_eq!(warnings.matches("<DOC002>").count(), 1, "{warnings}");
        for code in ["DOC001", "DOC004"] {
            assert!(!warnings.contains(code), "{warnings}");
        }

        let denied = build(
            root,
            input,
            &[
                "-D",
                "missing_docs",
                "-D",
                "missing_param_docs",
                "-D",
                "doc_integrity",
                "-A",
                "missing_docs",
            ],
            false,
        );
        for expected in [
            "DOC001",
            "DOC002",
            "DOC004",
            "OldName",
            "undocumented",
            "value",
        ] {
            assert!(denied.contains(expected), "{expected}: {denied}");
        }
        let escalated = build(
            root,
            input,
            &[
                "--deny-warnings",
                "-W",
                "missing_docs",
                "-A",
                "doc_integrity",
            ],
            false,
        );
        assert!(escalated.contains("DOC001"), "{escalated}");
        assert!(!escalated.contains("DOC002"), "{escalated}");
        assert!(!escalated.contains("DOC004"), "{escalated}");

        let integrity = build(root, input, &["-D", "warnings"], false);
        assert!(integrity.contains("DOC002"), "{integrity}");
        assert!(!integrity.contains("DOC001"), "{integrity}");
        assert!(!integrity.contains("DOC004"), "{integrity}");
    }
}

#[test]
fn a_sibling_cannot_hide_a_broken_checked_example() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(
        root.join("verum.toml"),
        "[cog]\nname = 'app'\nversion = '0.1.0'\n",
    )
    .unwrap();
    fs::write(root.join("src/main.vr"), "fn main() {}\n").unwrap();
    fs::write(
        root.join("src/helper.vr"),
        "/// Example.\n/// ```verum,check\n/// fn incomplete(\n/// ```\npublic fn helper() {}\n",
    )
    .unwrap();
    let denied = build(
        root,
        ".",
        &["-F", "doc_integrity", "-A", "doc_integrity"],
        false,
    );
    for expected in ["DOC005", "helper.vr"] {
        assert!(denied.contains(expected), "{expected}: {denied}");
    }
}
