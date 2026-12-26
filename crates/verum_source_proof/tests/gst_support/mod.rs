//! Bounded source replay and independent checking of the emitted judgment.
use std::path::Path;
use verum_proof::{
    admission::{self, ReplayOutcome},
    process,
    proof_checker::Term,
};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS, finite,
};

pub fn check(profile: &str, name: &str, source: &str, expected: SourceOutcome) -> SourceReport {
    let request = SourceRequest {
        profile: profile.into(),
        declaration: name.into(),
        source: source.into(),
    };
    let witness = profile == finite::PROFILE && expected == SourceOutcome::Rejected;
    let wire = process::run_worker_with_limits(
        Path::new(env!("CARGO_BIN_EXE_verum-source-replay")),
        if witness {
            "--check-requires"
        } else {
            "--worker"
        },
        &serde_json::to_vec(&request).unwrap(),
        WORKER_LIMITS,
    )
    .expect("bounded source replay");
    let (report, status) = SourceReport::decode_for_mode(&wire, &request, witness).unwrap();
    assert_eq!(status, expected, "{name}: {:?}", report.diagnostic);
    if status == SourceOutcome::Verified {
        let judgment = report.judgment.as_ref().unwrap();
        let closed = report
            .telescope
            .iter()
            .rev()
            .fold(report.conclusion.clone().unwrap(), |body, binder| {
                Term::pi(binder.domain.clone(), body)
            });
        assert_eq!(judgment.statement, closed);
        let replay = admission::replay(&serde_json::to_vec(judgment).unwrap());
        assert_eq!(replay.outcome, ReplayOutcome::Accepted);
        assert_eq!(report.native.as_ref(), Some(&replay));
    } else {
        assert!(report.judgment.is_none());
    }
    report
}

pub fn reject_pi(name: &str, source: &str, old: &str, new: &str) {
    assert_eq!(source.matches(old).count(), 1, "{name}: {old}");
    let report = check(
        PROFILE,
        name,
        &source.replace(old, new),
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "ill_typed_source");
    assert!(report.native.is_none());
}
