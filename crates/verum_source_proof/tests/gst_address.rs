//! GST 279c56f, tests/Compare.lean and MathFoundations.ToposUHM.DimensionPinch.
//! The general register claim assumes independent N, k, c, a normalized cochain
//! with no dark pairs, c > 2, (N + 1)c = 2^N and a single left inverse on all
//! N + 1 labels. These tests cover injectivity and concrete models only.
//! They neither derive the general cardinality bounds nor invoke T-224's
//! code-equivalence hypothesis or establish the broader T-349 claim.
use std::path::Path;
use verum_common::Text;
use verum_proof::{
    admission::{self, ReplayOutcome},
    process,
    proof_checker::Term,
};
use verum_source_proof::{
    PROFILE, SourceOutcome, SourceReport, SourceRequest, WORKER_LIMITS, finite,
};

const INJECTIVE: &str = include_str!("gst_address/injective.vr");
const LABELS: &str = include_str!("gst_address/labels.vr");
const SIGNS: &str = include_str!("gst_address/signs.vr");

fn check(profile: &str, name: &str, source: &str, expected: SourceOutcome) -> SourceReport {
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

#[test]
fn a_shared_left_inverse_separates_labels_on_arbitrary_carriers() {
    let name = "left_inverse_injective";
    let report = check(PROFILE, name, INJECTIVE, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 8);
    // Under the final collision hypothesis, y and x are variables 1 and 2.
    assert!(matches!(report.conclusion, Some(Term::Id { ty, lhs, rhs })
        if *ty == Term::var(7) && *lhs == Term::var(2) && *rhs == Term::var(1)));
    let broken = INJECTIVE.replace("rewrite(collision); ", "");
    let failed = check(PROFILE, name, &broken, SourceOutcome::Rejected);
    assert_eq!(failed.diagnostic.unwrap().code, "ill_typed_source");
    assert!(failed.native.is_none());
}

fn finite_contract(name: &str, source: &str, cases: usize) {
    let report = check(finite::PROFILE, name, source, SourceOutcome::Verified);
    let binding = report.implementation.unwrap();
    assert_eq!(binding.input_cases, cases);
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    assert_eq!(binding.obligations.len(), 1);
    assert_eq!(binding.obligations[0].owner, report.source);
}

fn counterexample(name: &str, source: &str, arguments: &[&str]) {
    let report = check(finite::PROFILE, name, source, SourceOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.expect("constructive counterexample");
    assert!(
        witness
            .arguments
            .iter()
            .map(|a| a.as_str())
            .eq(arguments.iter().copied())
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}

#[test]
fn hamming_columns_and_bit_decoder_are_inverse_in_both_directions() {
    finite_contract("reads_label", LABELS, 8);
    finite_contract("reads_address", LABELS, 8);
    let collision = LABELS.replace("if a { Label.L7 }", "if a { Label.L6 }");
    counterexample("reads_label", &collision, &["Label[7]"]);
    counterexample("reads_address", &collision, &["true", "true", "true"]);
}

fn displacement(h: u8) -> Text {
    // Enumerate the seven nonzero displacements once. Each proof quantifies
    // all 8 × 8 operand pairs. A single nine-bit proof exceeds the byte cap.
    assert!((1..8).contains(&h));
    format!(
        "{SIGNS}\nfn displaced(a: Bool, b: Bool, c: Bool, x: Bool, y: Bool, z: Bool) -> Bool ensures result {{
            probe(a,b,c,x,y,z,{},{},{})
        }}",
        h & 1 != 0, h & 2 != 0, h & 4 != 0,
    ).into()
}

#[test]
fn three_bit_cayley_dickson_table_has_no_dark_pair_at_either_polarity() {
    finite_contract("unit", SIGNS, 8);
    for h in 1..8 {
        finite_contract("displaced", &displacement(h), 64);
    }
    let broken_unit = SIGNS.replace("(x || y) != z", "(x || y) == z");
    counterexample("unit", &broken_unit, &["false", "false", "true"]);
    // Omitting the last doubling sign darkens the zero/zero probe at h = 4.
    let broken_sign = displacement(4).replace("c && ((x || y) != z)", "c && (x || y)");
    counterexample("displaced", &broken_sign, &["false"; 6]);
}

// Independent host enumeration of radius-one balls, outside native proof replay.
// An exact count alone could hide coincident balls and uncovered words.
fn hamming_packing(n: usize, expected: usize) {
    let mut multiplicity = verum_common::List::new();
    multiplicity.resize(1usize << n, 0u8);
    let mut centers = 0;
    for word in 0..multiplicity.len() {
        let syndrome = (0..n)
            .filter(|i| word & (1 << i) != 0)
            .fold(0, |sum, i| sum ^ (i + 1));
        if syndrome == 0 {
            centers += 1;
            multiplicity[word] += 1;
            for i in 0..n {
                multiplicity[word ^ (1 << i)] += 1;
            }
        }
    }
    assert_eq!(centers, expected);
    assert!(centers > 2 && (n + 1) * centers == multiplicity.len());
    assert!(multiplicity.iter().all(|count| *count == 1));
}

#[test]
fn packing_and_a_shared_decoder_do_not_exclude_fifteen_without_visibility() {
    hamming_packing(7, 16);
    hamming_packing(15, 2048);
    finite_contract("reads_extended", LABELS, 16);
    let lost_bit = LABELS.replace("if d { Half.Upper }", "if d { Half.Lower }");
    counterexample("reads_extended", &lost_bit, &["Label[0]", "Half[1]"]);

    finite_contract("unit4", SIGNS, 16);
    finite_contract("dark_origin4", SIGNS, 16);
    let claimed_visibility = SIGNS.replace("|| !visible(", "|| visible(");
    counterexample(
        "dark_origin4",
        &claimed_visibility,
        &["false", "false", "false", "true"],
    );
}
