//! T-96. See docs/architecture/gst-analysis.md for the hypotheses and the
//! separation between the conditional proofs and the concrete countermodel.
mod gst_support;

use gst_support::{check, reject_pi};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{PROFILE, SourceOutcome, finite};

const FEEDBACK: &str = include_str!("gst_analysis/feedback.vr");
const EXCESS: &str = include_str!("gst_analysis/excess.vr");
const PROJECTOR: &str = include_str!("gst_analysis/projector.vr");

#[test]
fn stationary_nonuniform_state_needs_active_nontrivial_feedback() {
    let name = "stationary_feedback";
    let report = check(PROFILE, name, FEEDBACK, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 28);
    // Σ hp : positive(a). (Y = A) → bottom, under the full telescope.
    let v = Term::var;
    assert_eq!(
        report.conclusion,
        Some(Term::sigma(
            Term::app(v(17), v(9)),
            Term::pi(Term::id_ty(v(27), v(8), v(9)), v(25))
        ))
    );
    reject_pi(name, FEEDBACK, "->Path<M>(A,U)", "->Path<M>(Y,U)");
    reject_pi(name, FEEDBACK, "fn(Path<R>(a,origin))", "fn(Path<R>(a,a))");
    reject_pi(
        name,
        FEEDBACK,
        "(Y == A) implies bottom",
        "(Y == U) implies bottom",
    );
}

#[test]
fn positive_real_witness_for_the_complex_trace_difference() {
    let name = "overlap_excess";
    let report = check(PROFILE, name, EXCESS, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 24);
    // Σ e : R. Σ h : pos(e). gap = embed(e)
    let v = Term::var;
    assert_eq!(
        report.conclusion,
        Some(Term::sigma(
            v(23),
            Term::sigma(
                Term::app(v(18), v(0)),
                Term::id_ty(v(24), v(6), Term::app(v(21), v(1)))
            )
        ))
    );
    reject_pi(name, EXCESS, "dephasing: pos(alpha)", "dephasing: pos(a)");
    reject_pi(name, EXCESS, "gap == embed(e)", "gap == embed(coh)");
}

fn rejected_projector(source: &str, position: [&str; 2]) {
    let report = check(
        finite::PROFILE,
        "projector_balance",
        source,
        SourceOutcome::Rejected,
    );
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let counter = report.counterexample.unwrap();
    assert!(counter.arguments.iter().map(|a| a.as_str()).eq(position));
    let replay = admission::replay(&serde_json::to_vec(&counter.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, counter.native);
}

#[test]
fn zero_hamiltonian_allows_a_fixed_diagonal_projector() {
    let report = check(
        finite::PROFILE,
        "projector_balance",
        PROJECTOR,
        SourceOutcome::Verified,
    );
    let binding = report.implementation.unwrap();
    assert_eq!(binding.input_cases, 49);
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    // The complete graph gives (HA)[0,1] = 0 and (AH)[0,1] = 1.
    rejected_projector(
        &PROJECTOR.replace("Bool { false }", "Bool { !same(i,j) }"),
        ["Axis[0]", "Axis[1]"],
    );
    // Replacing the target by a different trace-one projector breaks fixedness.
    rejected_projector(
        &PROJECTOR.replace(
            "Bool { projector(i,j) }",
            "Bool { same(i,Axis.I1) && same(j,Axis.I1) }",
        ),
        ["Axis[0]", "Axis[0]"],
    );
}

#[test]
fn integer_cross_check_of_the_scaled_projector() {
    // Direct products of B = 7 |0><0| and H = 0. No projector shortcuts.
    let mut b = [[0i32; 7]; 7];
    b[0][0] = 7;
    let h = [[0i32; 7]; 7];
    let y = b;
    let product = |x: &[[i32; 7]; 7], z: &[[i32; 7]; 7], i: usize, j: usize| {
        (0..7).map(|k| x[i][k] * z[k][j]).sum::<i32>()
    };
    let mut trace = 0;
    let mut purity = 0;
    let mut overlap = 0;
    let mut coherence = 0;
    for i in 0..7 {
        trace += b[i][i];
        purity += product(&b, &b, i, i);
        overlap += product(&b, &y, i, i);
        for j in 0..7 {
            assert_eq!(product(&h, &b, i, j), product(&b, &h, i, j));
            if i != j {
                coherence += b[i][j] * b[i][j];
            }
        }
    }
    assert_ne!(b[0][0], 1); // 7 U = I.
    assert_eq!((trace, purity, coherence, overlap - purity), (7, 49, 0, 0));
}
