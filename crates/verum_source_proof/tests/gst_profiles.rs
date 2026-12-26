//! T6301, goal:strata:profiles. Bounded fits_spec, then separate reductions
//! of the real listed role schemes. See gst_profiles/README.md for scope.
#[allow(dead_code)]
mod gst_support;

use gst_support::check;
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{SourceOutcome, finite};

const PAIR: &str = include_str!("gst_profiles/bounded.vr");
const ROLES: &str = include_str!("gst_profiles/roles.vr");

fn accepted(source: &str, name: &str, arity: usize) -> admission::Judgment {
    let report = check(finite::PROFILE, name, source, SourceOutcome::Verified);
    let binding = report.implementation.unwrap();
    assert_eq!(binding.input_cases, 1 << arity);
    let expected = (0..arity).fold(finite::boolean(), |rest, _| {
        Term::pi(finite::boolean(), rest)
    });
    assert_eq!(binding.function_type, expected);
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    assert_eq!(binding.obligations.len(), 1);
    assert_eq!(binding.obligations[0].owner, report.source);
    let judgment = report.judgment.unwrap();
    assert_eq!(judgment.statement, judgment.certificate.claimed_type);
    judgment
}

fn rejected(source: &str, name: &str, old: &str, new: &str, bits: &str) {
    assert_eq!(source.matches(old).count(), 1, "{name}: {old}");
    let report = check(
        finite::PROFILE,
        name,
        &source.replace(old, new),
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.expect("missing checked witness");
    assert!(
        witness
            .arguments
            .iter()
            .map(|arg| arg.as_str())
            .eq(bits.bytes().map(|b| match b {
                b'0' => "false",
                b'1' => "true",
                _ => panic!("bad bit"),
            })),
        "{name}: {:?}",
        witness.arguments
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}

#[test]
fn two_rows_over_finite_and_lower_against_all_four_valuations() {
    // Each suffix fixes want A, want B and no Finite. Check the actual
    // specialization as well as the count to exclude a duplicated slice.
    for mask in 0..8 {
        let name = format!("fits_{mask:03b}");
        let (wa, wb, nf) = (mask & 4 != 0, mask & 2 != 0, mask & 1 != 0);
        let expected = format!(
            "fn {name}(yf: Bool, yl: Bool, nl: Bool, af: Bool, al: Bool, bf: Bool, bl: Bool) -> Bool\n    ensures result\n{{\n    agrees(yf,yl,{nf},nl,af,al,bf,bl,{wa},{wb})\n}}"
        );
        assert_eq!(PAIR.matches(expected.as_str()).count(), 1);
        let mut proof = accepted(PAIR, &name, 7);
        if mask == 0 {
            // Changing only a proof must fail even if the function and
            // claimed statement still agree with the requested profile.
            let Term::Let { body, .. } = &mut proof.certificate.term else {
                panic!()
            };
            let Term::Lam(_, induction) = body.as_mut() else {
                panic!()
            };
            let Term::Induct { cases, .. } = induction.as_mut() else {
                panic!()
            };
            assert_eq!(cases.len(), 2);
            cases.pop();
            let replay = admission::replay(&serde_json::to_vec(&proof).unwrap());
            assert_eq!(replay.outcome, ReplayOutcome::Rejected);
        }
    }
}

#[test]
fn both_implications_are_sensitive_to_the_rows_conflict_and_witnesses() {
    for (name, old, new, bits) in [
        (
            "fits_000",
            "allowed && rowA && rowB",
            "allowed && rowA",
            "0000100",
        ),
        ("fits_110", "!(mf && ml) && ", "", "0000011"),
        ("fits_101", "(!nf || !mf) && ", "", "0001001"),
        ("fits_010", " || (wb && bl)", "", "0000101"),
        (
            "fits_000",
            "realizes(false,true,yf,yl,nf,nl,af,al,bf,bl,wa,wb)",
            "false",
            "0101010",
        ),
    ] {
        rejected(PAIR, name, old, new, bits);
    }
}

#[test]
fn the_nine_distinct_gst_inputs_have_exact_mask_laws() {
    for (name, arity) in [
        ("roles_unbound", 8),
        ("roles_inclusion", 2),
        ("roles_functions", 2),
        ("roles_tuples", 1),
        ("roles_maxconstant", 1),
        ("roles_maxorder", 1),
        ("roles_maxcycle", 1),
        ("roles_maxsilent", 1),
        ("roles_poweraccess", 2),
    ] {
        accepted(ROLES, name, arity);
    }
}

#[test]
fn selected_requirements_cannot_hide_conflicts_or_unwanted_roles() {
    for (name, old, new, bits) in [
        (
            "roles_unbound",
            "!(mFinite && mLower) &&",
            "true &&",
            "11001000",
        ),
        (
            "roles_unbound",
            "(w4 || !(mR1 && mR2 && mR3 && mR4 && mR5))",
            "true",
            "01000000",
        ),
        (
            "roles_inclusion",
            "let mR1 = true || w0 || w1;",
            "let mR1 = w0 || w1;",
            "00",
        ),
        ("roles_tuples", "!mR1 &&", "true &&", "1"),
        ("roles_poweraccess", "!mM3 &&", "true &&", "10"),
    ] {
        // Mutate the selected declaration only. Several schemes share rows.
        let body = ROLES
            .split(&format!("fn {name}("))
            .nth(1)
            .unwrap()
            .split_once("\n}")
            .unwrap()
            .0;
        assert_eq!(body.matches(old).count(), 1);
        let row = format!("fn {name}({body}\n}}");
        rejected(ROLES, name, &row, &row.replace(old, new), bits);
    }
}
