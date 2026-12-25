//! Keep complete SDK modules complete when their public APIs change.
use verum_ast::FileId;
use verum_fast_parser::VerumParser;
use verum_modules::documentation::collect;

#[test]
fn documented_modules_have_public_summaries_parameter_tags_and_resolvable_links() {
    for (path, source, required) in [
        (
            "core/base/result.vr",
            include_str!("../../../core/base/result.vr"),
            &["Result.Ok", "Validated.Invalid", "Validated.validate_all"][..],
        ),
        (
            "core/math/advanced.vr",
            include_str!("../../../core/math/advanced.vr"),
            &[
                "RoundingMode.RoundNearest",
                "PrecisionMode",
                "HostTensorView.write",
            ][..],
        ),
    ] {
        let module = VerumParser::new()
            .parse_module_str(source, FileId::new(1))
            .unwrap_or_else(|error| panic!("{path}: {error:?}"));
        let docs = collect(&module, source);
        for key in required {
            let entry = docs
                .items
                .iter()
                .find(|e| e.public && e.key == *key)
                .unwrap_or_else(|| panic!("{path}: missing exported declaration {key}"));
            assert!(entry.has_description, "{path}: {key}");
        }
        if let Some(issue) = docs.issues.iter().find(|issue| issue.public) {
            let line = 1 + source[..issue.span.start as usize].matches('\n').count();
            panic!("{path}:{line} {} {}", issue.code, issue.message);
        }
    }
}
