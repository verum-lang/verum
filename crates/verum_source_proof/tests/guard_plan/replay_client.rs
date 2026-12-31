//! Pure controls. No process needs to start: a different complete root must
//! be rejected by the supervisor before consulting the configured executable.
use super::*;

const NAME: &str = "permit";
const SOURCE: &str = r#"@verify(formal)
fn permit(enabled: Bool, now: Int, cutoff: Int) -> Bool
    requires now >= 0
    ensures (!enabled) -> !result
    ensures ((now >= cutoff) -> !result) && ((now >= cutoff) -> !result)
{
    enabled && now < cutoff
}
"#;

fn selected(source: &str) -> FilePlan {
    FilePlan::prepare(source, Scope::Only(&[NAME])).unwrap()
}

#[test]
fn two_equal_formulas_have_different_occurrence_bindings() {
    let file = selected(SOURCE);
    let pin = sha256(line(&file).unwrap().as_slice());
    let left = Review::prepare(SOURCE, &file, &pin, 1, 0).unwrap();
    let right = Review::prepare(SOURCE, &file, &pin, 1, 1).unwrap();
    assert_eq!(left.obligation.statement(), right.obligation.statement());
    assert_ne!(left.address.component_id, right.address.component_id);
    assert_ne!(left.address.component_span, right.address.component_span);
    let a = left.target.as_slice();
    let b = right.target.as_slice();
    assert_ne!(a, b);
    assert!(right.bind(a, &sha256(a)).is_err());
    assert!(left.bind(a, &sha256(b)).is_err());
    let short = &a[..a.len() - 1];
    assert!(left.bind(short, &sha256(short)).is_err());
    let header = left.bind(a, &sha256(a)).unwrap();
    let other = right.bind(b, &sha256(b)).unwrap();
    let mut packet = emit(&left, header.clone()).unwrap();
    assert!(judgment(header.as_slice(), packet.as_slice()).is_ok());
    assert!(judgment(other.as_slice(), packet.as_slice()).is_err());
    packet.pop();
    assert!(judgment(header.as_slice(), packet.as_slice()).is_err());
    packet.extend_from_slice(b"\n{}\n");
    assert!(judgment(header.as_slice(), packet.as_slice()).is_err());
}

#[test]
fn pin_whole_source_and_require_the_complete_ordered_plan() {
    let file = selected(SOURCE);
    let pin = sha256(line(&file).unwrap().as_slice());
    let reviewed = Review::prepare(SOURCE, &file, &pin, 0, 0).unwrap();
    let (status, bytes) = run(&["statement", NAME, &pin, "0", "0"], SOURCE).unwrap();
    assert_eq!(status, 0);
    assert_eq!(bytes.as_slice(), reviewed.target.as_slice());
    assert!(Review::prepare(SOURCE, &file, &pin, 1, 2).is_err());
    for changed in [
        SOURCE.replace("enabled && now < cutoff", "false"),
        SOURCE.replace("requires now >= 0", "requires cutoff >= 0"),
        SOURCE.replace("now >= cutoff", "cutoff >= now"),
        SOURCE.replace(" && ((now >= cutoff) -> !result)", ""),
        format!("// shifted source\n{SOURCE}"),
    ] {
        let next = selected(&changed);
        assert!(Review::prepare(&changed, &next, &pin, 0, 0).is_err());
        assert!(Review::prepare(&changed, &file, &pin, 0, 0).is_err());
        let next_pin = sha256(line(&next).unwrap().as_slice());
        let candidate = Review::prepare(&changed, &next, &next_pin, 0, 0).unwrap();
        let bytes = candidate.target.as_slice();
        assert!(reviewed.bind(bytes, &sha256(bytes)).is_err());
    }
}

#[test]
fn even_a_correct_header_cannot_transport_a_different_judgment() {
    let file = selected(SOURCE);
    let pin = sha256(line(&file).unwrap().as_slice());
    let expected = Review::prepare(SOURCE, &file, &pin, 0, 0).unwrap();
    let alternate = Review::prepare(SOURCE, &file, &pin, 1, 0).unwrap();
    let target = expected.target.as_slice();
    let header = expected.bind(target, &sha256(target)).unwrap();
    let relabeled = emit(&alternate, header.clone()).unwrap();
    let raw = judgment(header.as_slice(), relabeled.as_slice()).unwrap();
    // The alternate term is valid for its own type (trusted fixture only).
    assert_eq!(admission::replay(raw).outcome, ReplayOutcome::Accepted);
    let report = replay_supervised_at(
        expected.obligation.statement(),
        Path::new("not-a-worker"),
        raw,
        ReplayLimits::default(),
    );
    assert_eq!(report.outcome, ReplayOutcome::Rejected);
    assert!(report.worker.is_none());
    assert_eq!(report.diagnostic.unwrap().code, "projection_mismatch");
}

#[test]
fn executable_byte_pin_is_checked_independently() {
    // A regular fixture suffices for the file hash. Never execute it.
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    check_worker(&fixture, &sha256(include_bytes!("../../Cargo.toml"))).unwrap();
    assert!(check_worker(&fixture, &"0".repeat(64)).is_err());
}
