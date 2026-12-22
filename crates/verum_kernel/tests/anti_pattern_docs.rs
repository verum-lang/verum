//! The diagnostic and audit surfaces consume the rejected verdict's metadata.
use verum_kernel::{
    arch_anti_pattern::{AntiPatternCode, AntiPatternViolation, Severity},
    verdict::VerificationVerdict,
};

#[test]
fn rejected_verdict_preserves_the_catalog_link_for_every_diagnostic() {
    for code in AntiPatternCode::full_list() {
        let violation = AntiPatternViolation {
            code,
            severity: Severity::Error,
            summary: code.name().into(),
            human_message: code.description().into(),
            auto_fix_suggestion: None,
        };
        let VerificationVerdict::Rejected { counterexample, .. } = violation.into_verdict() else {
            panic!("{} lost its rejection", code.code());
        };
        let url = counterexample
            .metadata
            .get("docs_url")
            .expect("catalog link");
        assert_eq!(url, &code.docs_url());
        let (page, fragment) = url.split_once('#').expect("per-pattern anchor");
        assert!(page.starts_with("https://verum-lang.org/docs/architecture-types/anti-patterns/"));
        assert!(page.ends_with('/'));
        let label = code.code().strip_prefix("ATS-V-").unwrap();
        assert_eq!(fragment, label.to_ascii_lowercase());
        assert_eq!(
            counterexample
                .metadata
                .get("code")
                .map(|value| value.as_str()),
            Some(code.code())
        );
    }
}
