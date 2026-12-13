//! Keep the examples shared by CLI explanations and Studio executable.
use std::process::Command;
use verum_common::Text;

#[test]
fn the_same_explanation_is_available_by_code_and_number() {
    let entry = verum_diagnostics::get_explanation("E404").unwrap();
    for code in ["404", "e404", "E404"] {
        let result = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args(["explain", code])
            .env("NO_COLOR", "1")
            .output()
            .unwrap();
        assert!(result.status.success());
        let output = Text::from(std::str::from_utf8(&result.stdout).unwrap());
        assert!(output.contains(entry.title.as_str()), "{output}");
        assert!(
            output.contains("count: cout") && output.contains("List<Int>"),
            "{output}"
        );
    }
}

#[test]
fn e404_examples_fail_at_the_named_code_and_recheck_after_the_edit() {
    let entry = verum_diagnostics::get_explanation("E404").unwrap();
    let dir = tempfile::tempdir().unwrap();
    assert!(entry.examples.len() >= 2);
    for (index, example) in entry.examples.iter().enumerate() {
        for (fixed, source) in [
            (false, &example.code),
            (true, example.correct.as_ref().unwrap()),
        ] {
            let path = dir.path().join(format!("case_{index}_{fixed}.vr"));
            std::fs::write(&path, source.as_bytes()).unwrap();
            let result = Command::new(env!("CARGO_BIN_EXE_verum"))
                .current_dir(dir.path())
                .env("NO_COLOR", "1")
                .arg("check")
                .arg(path)
                .output()
                .unwrap();
            let output = format!(
                "{}{}",
                std::str::from_utf8(&result.stdout).unwrap(),
                std::str::from_utf8(&result.stderr).unwrap()
            );
            assert_eq!(result.status.success(), fixed, "{source}\n{output}");
            if !fixed {
                assert!(output.contains("error<E404>"), "{source}\n{output}");
            }
        }
    }
}

#[test]
fn the_leading_zero_distinguishes_specialization_from_an_abi_mismatch() {
    for (input, expected) in [
        ("E0801", "Native compilation could not specialize a function"),
        ("0801", "Native compilation could not specialize a function"),
        ("E801", "ABI mismatch"),
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_verum"))
            .args(["explain", input])
            .env("NO_COLOR", "1")
            .output()
            .unwrap();
        assert!(result.status.success());
        let output = std::str::from_utf8(&result.stdout).unwrap();
        assert!(output.contains(expected), "{output}");
        assert_eq!(output.contains("protocol witness"), input != "E801", "{output}");
    }
}
