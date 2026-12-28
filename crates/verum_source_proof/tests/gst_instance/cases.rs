//! Closed native applications to the canonicalized partial-event inputs.
use super::{
    decision::*,
    event::{bind, filtering, specialize},
    exact_with,
    filter::*,
    labelled,
    nat::*,
    projection::project,
    quick::decision_rule,
    relabel, theorem,
};
use serde::Deserialize;
use verum_common::{List, Maybe};
use verum_proof::proof_checker::Term;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    id: usize,
    output: List<usize>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    field_only: bool,
    positions: List<usize>,
    candidates: List<Row>,
    observation: Maybe<List<usize>>,
    retained: List<usize>,
    decision: Maybe<List<usize>>,
}

fn bit(flag: bool) -> Term {
    if flag { yes() } else { no() }
}

fn contents(xs: &Maybe<List<usize>>) -> Term {
    xs.as_ref().map_or_else(empty, |xs| literal(xs.as_slice()))
}

impl Input {
    // Dense natural labels in encounter order. Recursing past the last
    // entry returns the empty list; no such key belongs to candidates.
    fn output(&self) -> Term {
        self.candidates.iter().enumerate().rev().fold(
            Term::lam(nat(), empty()),
            |rest, (id, row)| {
                assert_eq!(id, row.id);
                Term::lam(
                    nat(),
                    induct(
                        v(0),
                        Term::lam(nat(), items()),
                        [
                            literal(row.output.as_slice()),
                            lam([nat(), items()], Term::app(rest, v(1))),
                        ],
                    ),
                )
            },
        )
    }

    fn keys(&self) -> Term {
        literal(
            self.candidates
                .iter()
                .map(|row| row.id)
                .collect::<List<_>>()
                .as_slice(),
        )
    }

    // Use native local definitions for the same seven fields and filter.
    // This keeps the comparator shared across both recursive decisions.
    fn apply(&self, bound: Term, body: Term) -> Term {
        let fields = [
            bound,
            self.output(),
            literal(self.positions.as_slice()),
            bit(self.observation.is_some()),
            contents(&self.observation),
            bit(self.decision.is_some()),
            contents(&self.decision),
            bit(self.field_only),
        ];
        let call = apply(
            specialize(),
            [
                self.keys(),
                literal(self.retained.as_slice()),
                Term::refl(yes()),
            ],
        );
        fields
            .into_iter()
            .rev()
            .fold(filtering(bind(call, body)), |body, item| bind(item, body))
    }

    fn valid(&self) -> Term {
        let out = self.output();
        let seen = || holds(bit(self.observation.is_some()));
        let fit = || {
            let proj = |xs| apply(project(), [literal(self.positions.as_slice()), xs]);
            Term::pi(
                seen(),
                Term::id_ty(
                    items(),
                    proj(Term::app(out.clone(), v(2))),
                    proj(contents(&self.observation)),
                ),
            )
        };
        let active = || bit(self.decision.is_some());
        let some = Term::sigma(nat(), Term::sigma(member(self.keys(), v(0)), fit()));
        let all = pi(
            [nat(), member(self.keys(), v(0)), fit()],
            Term::id_ty(
                items(),
                Term::app(out.clone(), v(2)),
                contents(&self.decision),
            ),
        );
        let guard = Term::pi(holds(active()), Term::sigma(seen(), Term::sigma(some, all)));
        let policy = Term::pi(
            holds(bit(self.field_only)),
            Term::id_ty(boolean(), active(), no()),
        );
        Term::sigma(
            exact_with(self.keys(), self.retained.as_slice(), fit()),
            Term::sigma(guard, policy),
        )
    }
}

// The reduction crate checks these numeric inputs against Case::parse
// on the byte-pinned GST fixture. No source path is needed at replay.
fn inputs() -> [Input; 5] {
    serde_json::from_str(include_str!("events.json")).unwrap()
}

fn import() -> Term {
    let proof = theorem("quick_iff");
    Term::app(Term::lam(proof.statement, v(0)), proof.certificate.term)
}

#[test]
fn canonical_events_reduce_the_two_returned_decisions() {
    let bound = import();
    let names = [
        "quick_iff_ambiguity",
        "quick_iff_shared_output",
        "quick_iff_missing",
        "quick_iff_disjoint",
        "quick_iff_coordinate",
    ];
    for (name, mut input) in names.into_iter().zip(inputs()) {
        let proof = input.apply(
            bound.clone(),
            Term::app(Term::fst(decision_rule(v(0))), Term::refl(yes())),
        );
        let instance = labelled(name, proof, input.valid());
        // Remains ordered. The extra ID has no owner.
        input.retained.push(input.candidates.len());
        relabel::check(name, &instance, input.valid());
    }
}

#[test]
fn a_decision_with_an_unobserved_conflict_is_refuted() {
    let [_, mut shared, _, _, _] = inputs();
    let original = shared.valid();
    // Same projection, same retained list. The second candidate now
    // disagrees with the actual decision in an unobserved coordinate.
    shared.candidates[1].output[1] = shared.observation.as_ref().unwrap()[1];
    let contradiction = Term::lam(
        shared.valid(),
        Term::app(clash(), Term::app(Term::snd(decision_rule(v(1))), v(0))),
    );
    let name = "quick_iff_conflict";
    let instance = labelled(
        name,
        shared.apply(import(), contradiction),
        denial(shared.valid()),
    );
    relabel::check(name, &instance, denial(original));
}
