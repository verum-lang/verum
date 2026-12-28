//! Check the same proof at two fully specified goals. A failed child or
//! inconsistent annotations do not count as a type-theoretic rejection.
use std::{
    env,
    fs::File,
    io::{BufWriter, Write},
    path::PathBuf,
};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    process,
    proof_checker::Term,
};

#[derive(serde::Serialize)]
struct Pair<'a> {
    original: &'a Judgment,
    substitution: Judgment,
}

pub fn check(name: &str, original: &Judgment, replacement: Term) {
    assert_eq!(original.statement, original.certificate.claimed_type);
    assert_ne!(original.statement, replacement);
    assert_eq!(
        original
            .certificate
            .metadata
            .get("declaration")
            .map(|s| s.as_str()),
        Some(name)
    );
    let mut substitution = original.clone();
    substitution.statement = replacement.clone();
    substitution.certificate.claimed_type = replacement;
    let pair = Pair {
        original,
        substitution,
    };
    let directory = env::var_os("VERUM_GST_TRANSFERS");
    assert_native(original, ReplayOutcome::Accepted, None);
    assert_native(
        &pair.substitution,
        ReplayOutcome::Rejected,
        Some("type_mismatch"),
    );
    // Only the opt-in transfer runner requests files. It supplies an empty
    // private directory. Never silently replace a stale or duplicate case.
    if let Some(dir) = directory {
        assert!(name.bytes().all(|c| c.is_ascii_lowercase() || c == b'_'));
        let path = PathBuf::from(dir).join(format!("{name}.json"));
        // Stream large terms without one disk write per JSON token.
        // Explicitly propagate a short write at the final boundary.
        let mut output = BufWriter::new(File::create_new(path).unwrap());
        serde_json::to_writer(&mut output, &pair).unwrap();
        output.flush().unwrap();
    }
}

pub(super) fn assert_native(input: &Judgment, outcome: ReplayOutcome, code: Option<&str>) {
    let worker = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            assert!(
                env::var_os("VERUM_GST_TRANSFERS").is_none(),
                "export requires the separate native worker"
            );
            PathBuf::from(env!("CARGO_BIN_EXE_verum-source-replay"))
        });
    let bytes = serde_json::to_vec(input).unwrap();
    let mut live = process::replay(&worker, &bytes);
    assert_eq!(live.outcome, outcome, "{:?}", live.diagnostic);
    assert_eq!(live.diagnostic.as_ref().map(|d| d.code.as_str()), code);
    assert!(live.worker.take().unwrap().installed.is_some());
    assert_eq!(live, admission::replay(&bytes));
}
