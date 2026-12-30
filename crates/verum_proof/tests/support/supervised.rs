//! Replay a closed judgment in another process and compare its complete
//! result and effective resource policy with the direct checker.
use verum_proof::{admission, proof_checker::Term as T};

#[cfg(not(unix))]
use verum_proof::admission::ReplayOutcome;

pub fn check(approved: &T, bytes: &[u8], local: &admission::Report) {
    use std::path::Path;
    use verum_proof::{
        limits::ReplayLimits, process::effective_limits, projection::replay_supervised_at,
    };

    let worker = Path::new(env!("CARGO_BIN_EXE_verum-proof"));
    let policy = ReplayLimits::default();
    let installed = effective_limits(policy.process);
    let mut checked = replay_supervised_at(approved, worker, bytes, policy);
    assert!(checked.is_consistent(), "{checked:?}");
    assert_eq!(checked.profile, "verum-native/1");
    assert_eq!(checked.checker, admission::checker_identity());
    assert_eq!(checked.limits, policy.admission);
    let receipt = checked.worker.take().expect("missing supervisor receipt");
    assert_eq!(receipt.requested, policy);
    #[cfg(unix)]
    {
        // Compare with the actual inherited ceilings. In particular, macOS
        // does not install an address-space limit and may cap stack below 16 MiB.
        assert_eq!(receipt.installed, Some(installed.unwrap()));
        assert_eq!(&checked, local);
    }
    #[cfg(not(unix))]
    {
        let _ = local;
        assert!(installed.is_err());
        assert!(receipt.installed.is_none());
        assert_eq!(checked.outcome, ReplayOutcome::Inconclusive);
        let d = checked.diagnostic.unwrap();
        assert_eq!(
            (d.stage.as_str(), d.code.as_str()),
            ("process", "sandbox_unavailable"),
        );
    }
}
