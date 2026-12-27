//! T6162. General labelled transition laws and small executable distinctions.
//! The mapping to a concrete scheduler and store is still an obligation.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome, finite};

const TRANSITIONS: &str = include_str!("gst_transition/transition.vr");
const COMMIT: &str = include_str!("gst_transition/commit.vr");

#[test]
fn a_strict_reissue_and_any_monotone_continuation_exclude_the_old_index() {
    let name = "stale_issue";
    let report = check(PROFILE, name, TRANSITIONS, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 15);
    // Under the final result type binder, compare old with now, not fresh.
    let issue = |state| Term::app(Term::var(11), Term::var(state));
    assert_eq!(
        report.conclusion,
        Some(Term::pi(
            Term::universe(0),
            Term::pi(Term::id_ty(Term::var(13), issue(5), issue(3)), Term::var(1))
        ))
    );
    for (old, new) in [
        (
            "lt(issue(old),issue(fresh)),",
            "lt(issue(fresh),issue(old)),",
        ),
        ("le(issue(x),issue(y)),", "le(issue(y),issue(x)),"),
        ("P(fresh),", "P(old),"),
    ] {
        reject_pi(name, TRANSITIONS, old, new);
    }
}

#[test]
fn arbitrary_replay_uses_the_same_transition_label_and_initial_reading() {
    let name = "replay_labels";
    let report = check(PROFILE, name, TRANSITIONS, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 17);
    assert_eq!(
        report.conclusion,
        Some(Term::id_ty(
            Term::var(14),
            Term::app(Term::var(12), Term::var(5)),
            Term::var(3)
        ))
    );
    let updated = "P(y,update(v,decode(encode(l)))))";
    for (old, new) in [
        ("rewrite(round(l)), ", ""),
        ("P(start,initial),", "P(finish,initial),"),
        (updated, "P(y,v))"),
        (updated, "P(x,update(v,decode(encode(l)))))"),
        ("observe(start),initial", "observe(finish),initial"),
    ] {
        reject_pi(name, TRANSITIONS, old, new);
    }
}

#[test]
fn finite_guards_and_order_cover_their_complete_boolean_domains() {
    for (name, arity) in [
        ("reassigned", 5),
        ("changed_context", 5),
        ("redelivery", 3),
        ("ordered", 3),
    ] {
        let report = check(finite::PROFILE, name, COMMIT, SourceOutcome::Verified);
        let binding = report.implementation.unwrap();
        assert_eq!(binding.input_cases, 1 << arity, "{name}");
        assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
        assert_eq!(binding.obligations.len(), 1);
        assert_eq!(binding.obligations[0].owner, report.source);
        let expected = (0..arity).fold(finite::boolean(), |body, _| {
            Term::pi(finite::boolean(), body)
        });
        assert_eq!(binding.function_type, expected, "{name}");
    }
}

fn counterexample(name: &str, old: &str, new: &str, expected: &str) {
    assert_eq!(COMMIT.matches(old).count(), 1, "{name}: {old}");
    let report = check(
        finite::PROFILE,
        name,
        &COMMIT.replace(old, new),
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.unwrap();
    let bits = expected.bytes().map(|b| match b {
        b'0' => "false",
        b'1' => "true",
        _ => panic!("invalid bit"),
    });
    assert!(
        witness.arguments.iter().map(|v| v.as_str()).eq(bits),
        "{old}"
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}

#[test]
fn stale_assignments_imports_and_retries_are_distinguishable() {
    // First two bits are equal: checking only the principal masks reissue.
    counterexample("reassigned", "(token==current)", "true", "00000");
    counterexample("reassigned", "true,true,b,b", "true,true,a,b", "01000");
    for check in [
        "(sender==assignee)",
        "(revision==head)",
        "(imported==pinned)",
        "(sample==observed)",
    ] {
        counterexample("changed_context", check, "true", "00000");
    }
    counterexample(
        "changed_context",
        "rights && (token",
        "true && (token",
        "00000",
    );
    counterexample("redelivery", "allowed && !occupied", "allowed", "001");
    counterexample("redelivery", "allowed && occupied", "occupied", "000");
    counterexample("redelivery", "(stored==body)", "true", "011");
}

#[test]
fn swaps_losses_stale_resets_and_an_incompatible_decoder_change_the_reading() {
    counterexample(
        "ordered",
        "advance(advance(initial,decode(left)),decode(right))",
        "advance(advance(initial,decode(right)),decode(left))",
        "001",
    );
    counterexample("ordered", "advance(initial,decode(left))", "initial", "000");
    counterexample(
        "ordered",
        "if clear { false }",
        "if clear { previous }",
        "001",
    );
    counterexample("ordered", "{ !bit }", "{ bit }", "001");
}
