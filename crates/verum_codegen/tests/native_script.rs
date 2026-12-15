//! The source compiler is absent in the native runtime. Exercise the actual
//! serialized Extended opcodes in a linked image, including ownership errors.
#![cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

use verum_common::Text;

const CLIENT: &str = r#"
fn run(e: Int) -> *const Byte {
    @intrinsic("script_engine_eval", e, "fn main() -> Int { 7 }")
}
fn main() -> Int {
    let e: Int = @intrinsic("script_engine_new");
    let second: Int = @intrinsic("script_engine_new_sandboxed", 10, 10, 10);
    if e <= 0 || second <= e { return 1; }
    if @intrinsic("script_engine_last_error_kind", e) != 0 { return 2; }
    let initial: Text = @intrinsic("script_engine_last_error", e);
    if initial.len() != 0 { return 3; }
    let first = run(e);
    if @intrinsic("script_outcome_is_ok", first) { return 4; }
    if @intrinsic("script_engine_last_error_kind", e) != 4 { return 5; }
    if @intrinsic("script_engine_last_error_kind", second) != 0 { return 6; }
    if @intrinsic("script_outcome_kind", first) != 0 { return 7; }
    let again = @intrinsic("script_engine_call", e, "invalid source", "absent");
    if @intrinsic("script_outcome_is_ok", again) { return 8; }
    if @intrinsic("script_engine_last_error_kind", e) != 4 { return 9; }
    let last: Text = @intrinsic("script_engine_last_error", e);
    let output: Text = @intrinsic("script_engine_stdout", e);
    @intrinsic("script_engine_free", e);
    @intrinsic("script_outcome_free", first);
    let error: Text = @intrinsic("script_outcome_error", again);
    let capture: Text = @intrinsic("script_outcome_stdout", again);
    let child = @intrinsic("script_outcome_list_elem_sub", again, 0);
    @intrinsic("script_outcome_free", again);
    if !@intrinsic("script_outcome_is_ok", child) { return 10; }
    if @intrinsic("script_outcome_kind", child) != 0 { return 11; }
    @intrinsic("script_outcome_free", child);
    if output.len() != 0 || capture.len() != 0 { return 12; }
    if last != "source compilation is unavailable (no compiler hook installed)" { return 13; }
    if error != last { return 14; }
    let sandbox_result = run(second);
    @intrinsic("script_outcome_free", sandbox_result);
    if @intrinsic("script_engine_last_error_kind", second) != 4 { return 15; }
    @intrinsic("script_engine_free", second);
    let next_id: Int = @intrinsic("script_engine_new");
    @intrinsic("script_engine_free", next_id);
    if next_id <= second { return 16; }
    73
}
"#;

#[test]
fn compiled_source_attempts_publish_independent_failures() {
    source_image::run(CLIENT);
}

#[test]
fn wrong_error_kinds_cannot_satisfy_the_client() {
    // Keep the source and the native path identical apart from the expected
    // error code. A missing test entry or a crash cannot pass this control.
    let mutant = CLIENT.replacen("!= 4", "!= 1", 1);
    let output = source_image::execute_module(source_image::module(&mutant), |_| {});
    assert_eq!(output.status.code(), Some(5));
}

#[test]
fn retired_and_cross_kind_handles_are_refused_before_access() {
    for invalid in [
        r#"@intrinsic("script_engine_free", e);
           let replacement = @intrinsic("script_engine_new");
           @intrinsic("script_engine_free", e);
           @intrinsic("script_engine_free", replacement);"#,
        r#"let o = @intrinsic("script_engine_eval", e, "");
           @intrinsic("script_outcome_free", o);
           @intrinsic("script_outcome_free", o);"#,
        r#"let o = @intrinsic("script_engine_eval", e, "");
           @intrinsic("script_outcome_free", o);
           let replacement = @intrinsic("script_engine_eval", e, "");
           @intrinsic("script_outcome_free", o);
           @intrinsic("script_outcome_free", replacement);"#,
        r#"let o = @intrinsic("script_engine_eval", e, "");
           @intrinsic("script_engine_free", o);"#,
        r#"@intrinsic("script_outcome_free", e);"#,
    ] {
        let source = format!(
            r#"fn main() -> Int {{
                let e: Int = @intrinsic("script_engine_new");
                {invalid}
                73
            }}"#
        );
        let output = source_image::execute_module(source_image::module(&source), |_| {});
        let stderr = Text::from_utf8_lossy(&output.stderr);
        // The linked image uses the default panic strategy with no handler.
        assert_eq!(output.status.code(), Some(134), "{invalid}: {stderr}");

        assert!(
            stderr.contains("invalid or expired script handle"),
            "{invalid}: {stderr}"
        );
    }
}
