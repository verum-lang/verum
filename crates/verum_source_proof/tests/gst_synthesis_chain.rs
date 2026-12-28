//! T6158: preserve the exact judgment across two presentations of a rule chain.
mod gst_support;
use gst_support::{check, reject_pi};
use verum_common::{List, Text};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    proof_checker::{Foundation, Term},
};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "reachable_goal";

fn chain(n: usize, have: bool) -> Text {
    let mut params = List::new();
    for i in 0..=n {
        params.push(format!("A{i}: Type"));
    }
    params.push("O: Type".into());
    params.push("r0: A0".into());
    let mut steps = List::new();
    let mut witness = "r0".to_owned();
    for i in 0..=n {
        if i > 0 {
            params.push(format!("r{i}: fn(A{}) -> A{i}", i - 1));
            witness = format!("r{i}({witness})");
        }
        if have {
            steps.push(format!("have s{i}: A{i} by exact({witness});"));
            witness = format!("s{i}");
        }
    }
    params.push(format!("r{}: fn(A{n}) -> O", n + 1));
    steps.push(format!("exact(r{}({witness}));", n + 1));
    format!(
        "public theorem {NAME}(\n    {}\n): O\nproof {{\n    {}\n}};\n",
        params.join(",\n    "),
        steps.join("\n    ")
    )
    .into()
}

fn verified(text: &str) -> Judgment {
    check(PROFILE, NAME, text, SourceOutcome::Verified)
        .judgment
        .unwrap()
}

// The result of each arrow is under one additional binder, so the
// de Bruijn indices of its two successive atom types coincide.
fn target(n: usize) -> Term {
    let mut goal = Term::var(n + 2);
    for _ in 0..=n {
        goal = Term::pi(Term::pi(Term::var(n + 2), Term::var(n + 2)), goal);
    }
    goal = Term::pi(Term::var(n + 1), goal);
    for _ in 0..n + 2 {
        goal = Term::pi(Term::universe(0), goal);
    }
    goal
}

fn body(j: &Judgment) -> &Term {
    let mut term = &j.certificate.term;
    while let Term::Lam(_, inner) = term {
        term = inner;
    }
    term
}

// Only a Let's body enters its binding. Its value still sees the old scope.
fn final_call(mut term: &Term) -> (&Term, usize) {
    let mut depth = 0;
    while let Term::Let { body, .. } = term {
        depth += 1;
        term = body;
    }
    (term, depth)
}

fn aliases(count: usize) -> Text {
    let mut text = format!("public theorem {NAME}(A: Type, x: A): A\nproof {{\n");
    let mut source = "x".to_owned();
    for i in 0..count {
        text.push_str(&format!("    have s{i}: A by exact({source});\n"));
        source = format!("s{i}");
    }
    text.push_str(&format!("    exact({source});\n}};\n"));
    text.into()
}

#[test]
fn aliases_keep_every_definition_and_the_final_reference() {
    let goal = Term::pi(Term::universe(0), Term::pi(Term::var(0), Term::var(1)));
    let old = verified(&aliases(126));
    let balanced = verified(&aliases(127));
    for j in [&old, &balanced] {
        assert_eq!(j.statement, goal);
        assert_eq!(j.certificate.claimed_type, goal);
    }
    // Two lambdas and 126 Lets fit exactly, preserving the original term.
    let mut expected = Term::var(0);
    for _ in 0..126 {
        expected = Term::Let {
            value: Box::new(Term::var(0)),
            body: Box::new(expected),
        };
    }
    assert_eq!(
        old.certificate.term,
        Term::lam(Term::universe(0), Term::lam(Term::var(0), expected))
    );

    // The same sequence one step longer has 128 leaves including exact(s126).
    // Each leaf must refer to the most recent binder, even inside a cut value.
    let mut pending = List::from_iter([(body(&balanced), 0usize)]);
    let (mut definitions, mut height) = (0, 0);
    while let Some((term, depth)) = pending.pop() {
        height = height.max(depth);
        match term {
            Term::Let { value, body } => {
                definitions += 1;
                pending.push((value.as_ref(), depth + 1));
                pending.push((body.as_ref(), depth + 1));
            }
            Term::Var(0) => {}
            _ => panic!("alias no longer refers to its immediate predecessor"),
        }
    }
    assert_eq!((definitions, height), (127, 7));
}

#[test]
fn an_earlier_alias_can_be_shared_with_the_final_reference() {
    let text = aliases(127)
        .replace("x: A", "x: A, other: A")
        .replace("exact(s126);", "exact(s1);");
    let j = verified(&text);
    let Term::Let { value, body: uses } = body(&j) else {
        panic!("expected a cut for the shared alias");
    };
    // s1, rather than x, other, s0 or the last local, must remain in scope.
    assert_eq!(
        **value,
        Term::Let {
            value: Box::new(Term::var(1)),
            body: Box::new(Term::var(0)),
        }
    );
    let mut first = uses.as_ref();
    while let Term::Let { value, .. } = first {
        first = value;
    }
    assert_eq!(*first, Term::var(0)); // s2 reads s1
    let (last, inner) = final_call(uses);
    assert!(inner > 0);
    assert_eq!(*last, Term::var(inner)); // exact(s1) after all intervening cuts

    // The final reference does not depend on s126. That definition must
    // still be checked, including its scope and the type of its source.
    let bad = text
        .replace("other: A", "B: Type, other: B")
        .replace("proof {", "proof {\n    have wrong: B by exact(other);");
    reject_pi(NAME, &bad, "exact(s125)", "exact(wrong)");
    let missing = text.replace("exact(s125)", "exact(s126)");
    let report = check(PROFILE, NAME, &missing, SourceOutcome::Rejected);
    assert!(report.native.is_none());
    assert_eq!(
        report.diagnostic.unwrap().code,
        "unbound_or_duplicate_binder"
    );
}

#[test]
fn exact_rule_chain_survives_the_old_depth_boundary() {
    for n in [1, 40, 41, 42, 48] {
        let inline = verified(&chain(n, false));
        let named = verified(&chain(n, true));
        for j in [&inline, &named] {
            assert_eq!(j.statement, target(n));
            assert_eq!(j.certificate.claimed_type, j.statement);
        }
        // Inline reaches exactly 128 at n=41, so preserve its original shape.
        if n <= 41 {
            assert!(matches!(body(&inline), Term::App(..)));
        } else {
            assert_eq!(inline.certificate.term, named.certificate.term);
        }
        let Term::Let { value, .. } = body(&named) else {
            panic!("expected a local derivation");
        };
        if n <= 40 {
            assert_eq!(**value, Term::var(n + 1));
        } else {
            assert!(matches!(**value, Term::Let { .. }));
        }
    }
}

#[test]
fn wrong_witness_or_missing_binding_never_reaches_admission() {
    reject_pi(NAME, &chain(42, true), "r43(s42)", "r43(s41)");
    reject_pi(NAME, &chain(42, false), "r42(r41(", "r41(r41(");
    let missing = chain(42, true).replace("r42(s41)", "r42(s42)");
    let report = check(PROFILE, NAME, &missing, SourceOutcome::Rejected);
    assert!(report.native.is_none());
    assert_eq!(
        report.diagnostic.unwrap().code,
        "unbound_or_duplicate_binder"
    );
}

#[test]
fn a_live_value_used_by_both_branches_stays_in_scope() {
    let text = chain(42, true)
        .replace("fn(A42) -> O", "fn(A42, A0) -> O")
        .replace("r43(s42)", "r43(s42, s0)");
    for (premises, seed, index) in [
        ("other: A0, r0: A0", "r0", 43),
        ("other: A0, r0: A0", "other", 44),
        ("r0: A0, other: A0", "r0", 44),
        ("r0: A0, other: A0", "other", 43),
    ] {
        let source = text
            .replace("r0: A0", premises)
            .replace("exact(r0)", &format!("exact({seed})"));
        let j = verified(&source);
        let Term::Let { value, body: uses } = body(&j) else {
            panic!("the shared witness escaped its scope");
        };
        // Both seeds have type A0. Type checking alone cannot distinguish them.
        assert_eq!(**value, Term::var(index));

        // The leftmost call r1(s0) sees only the new s0 above the telescope.
        let mut first = uses.as_ref();
        while let Term::Let { value, .. } = first {
            first = value;
        }
        assert_eq!(*first, Term::app(Term::var(43), Term::var(0)));

        // r43(s42, s0): s42 is innermost, s0 is outside every intervening
        // cut and r43 is the last parameter immediately outside s0.
        let (last, inner) = final_call(uses);
        assert!(inner > 0);
        assert_eq!(
            *last,
            Term::app(
                Term::app(Term::var(inner + 1), Term::var(0)),
                Term::var(inner)
            )
        );
    }
    reject_pi(NAME, &text, "r43(s42, s0)", "r43(s42, s1)");
}

#[test]
fn a_derived_witness_is_shared_only_when_the_two_uses_have_the_same_origin() {
    let text = chain(42, true)
        .replace("r0: A0", "other: A0, r0: A0")
        .replace("fn(A42) -> O", "fn(A42, A42) -> O");
    let shared = verified(&text.replace("r43(s42)", "r43(s42, s42)"));
    // Same goal and rules, but the second sequence starts from a distinct
    // premise of the same type. Collapsing those results would lose a use.
    let other = (1..=42).fold("other".to_owned(), |arg, i| format!("r{i}({arg})"));
    let separate = verified(&text.replace("r43(s42)", &format!("r43(s42, {other})")));
    assert_eq!(shared.statement, separate.statement);
    let (call, depth) = final_call(body(&shared));
    assert_eq!(
        *call,
        Term::app(Term::app(Term::var(depth), Term::var(0)), Term::var(0))
    );
    let (call, depth) = final_call(body(&separate));
    assert!(depth >= 2);
    assert_eq!(
        *call,
        Term::app(
            Term::app(Term::var(depth), Term::var(depth - 1)),
            Term::var(0)
        )
    );

    // Count actual applications and resolve the two seed parameters through
    // every intervening Let. Logical depth and binder count differ for App.
    let measure = |j: &Judgment| {
        let mut pending = List::from_iter([(body(j), 0usize, 0usize)]);
        let (mut calls, mut seeds, mut height) = (0, [0, 0], 0);
        while let Some((term, bindings, level)) = pending.pop() {
            height = height.max(level);
            match term {
                Term::App(f, x) => {
                    calls += 1;
                    pending.push((f.as_ref(), bindings, level + 1));
                    pending.push((x.as_ref(), bindings, level + 1));
                }
                Term::Let { value, body } => {
                    pending.push((value.as_ref(), bindings, level + 1));
                    pending.push((body.as_ref(), bindings + 1, level + 1));
                }
                Term::Var(index) => {
                    match index.checked_sub(bindings) {
                        Some(43) => seeds[0] += 1, // r0
                        Some(44) => seeds[1] += 1, // other
                        _ => {}
                    }
                }
                _ => panic!("unexpected node in a first-order derivation"),
            }
        }
        (calls, seeds, height)
    };
    let (calls, seeds, shared_depth) = measure(&shared);
    assert_eq!((calls, seeds), (42 + 2, [1, 0]));
    let (calls, seeds, separate_depth) = measure(&separate);
    assert_eq!((calls, seeds), (2 * 42 + 2, [1, 1]));
    assert!(shared_depth < separate_depth);
    assert!(
        serde_json::to_vec(&shared).unwrap().len() < serde_json::to_vec(&separate).unwrap().len()
    );
}

#[test]
fn smaller_policy_and_an_overdeep_statement_are_not_refutations() {
    let j = verified(&chain(42, true));
    let bytes = serde_json::to_vec(&j).unwrap();
    let at_depth = |max_depth| {
        admission::replay_with_limits(
            &bytes,
            Foundation::Intensional,
            admission::AdmissionLimits {
                max_depth,
                ..Default::default()
            },
        )
    };
    assert_eq!(at_depth(95).outcome, ReplayOutcome::Accepted);
    let tight = at_depth(94);
    assert_eq!(tight.outcome, ReplayOutcome::ResourceExhausted);
    assert_eq!(tight.diagnostic.unwrap().code, "structural_limit");
    // At n=62 even the unchanged Pi type has a path of 129 edges.
    let report = check(PROFILE, NAME, &chain(62, true), SourceOutcome::Inconclusive);
    let native = report.native.unwrap();
    assert_eq!(native.outcome, ReplayOutcome::ResourceExhausted);
    let diagnostic = native.diagnostic.unwrap();
    assert_eq!(diagnostic.stage, "admission");
    assert_eq!(diagnostic.code, "structural_limit");
}
