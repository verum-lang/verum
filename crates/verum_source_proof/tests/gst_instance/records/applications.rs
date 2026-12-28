//! Instantiate the same record fold for reconstruction and for filtering
//! by projected observations. The negative duplicate example has no order
//! premise and shows why it cannot be dropped from reconstruction.
use super::super::{
    decision::{boolean, clash, denial, holds, no, yes},
    equality::Shape,
    event::{bind, conditional, filtering_after},
    filter::{empty, items, literal, numeral, push},
    fold::{select, wanted},
    labelled,
    nat::*,
    projection::project,
    relabel,
};
use super::{
    cons, dictionary, fold_keys, fold_rows, keys, nil, proof, rows, sorted, statement, table,
};
use verum_proof::proof_checker::Term;

fn from_folds(body: Term) -> Term {
    Term::app(Term::lam(statement(false), body), proof())
}

fn constructor() -> Term {
    lam([nat(), items(), rows()], cons(v(2), v(1), v(0)))
}

fn copy(input: Term) -> Term {
    apply(fold_rows(), [rows(), nil(), constructor(), input])
}

pub(super) fn expand(ids: Term, outputs: Term) -> Term {
    apply(fold_keys(), [rows(), nil(), constructor(), outputs, ids])
}

fn decode(ids: Term, source: Term) -> Term {
    expand(ids, table(Shape::Number.compare(), source))
}

// Folding over the constructors returns exactly the original records.
// This is an induction, since recursion on a variable cannot reduce.
fn copy_identity() -> Term {
    let goal = Term::lam(rows(), Term::id_ty(rows(), copy(v(0)), v(0)));
    let step = lam(
        [
            nat(),
            items(),
            rows(),
            Term::id_ty(rows(), copy(v(0)), v(0)),
        ],
        Term::j(
            Term::lam(
                rows(),
                Term::id_ty(rows(), cons(v(4), v(3), copy(v(2))), cons(v(4), v(3), v(0))),
            ),
            Term::refl(cons(v(3), v(2), copy(v(1)))),
            v(0),
        ),
    );
    Term::lam(rows(), induct(v(0), goal, [Term::refl(nil()), step]))
}

// rs,lo,strict.
pub(super) fn input() -> [Term; 3] {
    [rows(), nat(), sorted(v(0), v(1))]
}

pub(super) fn roundtrip() -> verum_proof::admission::Judgment {
    let body = apply(
        v(3),
        [
            Shape::Number.compare(),
            rows(),
            nil(),
            constructor(),
            v(2),
            v(1),
            v(0),
        ],
    );
    let transfer = Term::j(
        Term::lam(rows(), Term::id_ty(rows(), decode(keys(v(3)), v(3)), v(0))),
        body,
        Term::app(copy_identity(), v(2)),
    );
    labelled(
        "record_roundtrip",
        from_folds(lam(input(), transfer)),
        reconstruction(v(2)),
    )
}

fn reconstruction(source: Term) -> Term {
    pi(
        input(),
        Term::id_ty(rows(), decode(keys(v(2)), source), v(2)),
    )
}

#[test]
fn reconstruct_every_output_at_its_original_key() {
    // Even with every key preserved, dropping its payload table is invalid.
    relabel::check("record_roundtrip", &roundtrip(), reconstruction(nil()));
}

// Apply the same projected decision as quick_iff_event with no trailing
// policy fields. Only the table and observation determine the filter.
fn comparison_type() -> Term {
    pi(
        [items(), items()],
        super::decision(Term::id_ty(items(), v(1), v(0))),
    )
}

fn indexed_filter() -> Term {
    lam(
        [dictionary(), items(), boolean(), items(), comparison_type()],
        filtering_after(0, apply(wanted(), [v(1), v(0)])),
    )
}

// positions,seen,observation,list equality,id,output,accumulator.
// Read the output from the record itself, without performing a lookup.
fn keep_at(positions: Term, seen: Term, observation: Term, compare: Term) -> Term {
    let projected = |n: usize| apply(project(), [v(6 + n), v(1 + n)]);
    let observed = |n: usize| apply(project(), [v(6 + n), v(4 + n)]);
    let fit = Term::pi(holds(v(5)), Term::id_ty(items(), projected(1), observed(1)));
    let decide = apply(
        conditional(),
        [
            v(5),
            Term::id_ty(items(), projected(0), observed(0)),
            apply(v(3), [projected(0), observed(0)]),
        ],
    );
    let reducer = lam(
        [
            items(),
            boolean(),
            items(),
            comparison_type(),
            nat(),
            items(),
            items(),
        ],
        apply(select(), [fit, push(v(2), v(0)), v(0), decide]),
    );
    apply(reducer, [positions, seen, observation, compare])
}

#[test]
fn filtering_records_returns_the_same_keys_as_quick_iff_event() {
    let name = "record_filter";
    // src,rs,lo,strict,positions,seen,observation
    let fields = || [items(), boolean(), items()];
    let application = apply(
        v(6),
        [
            Shape::Number.compare(),
            items(),
            empty(),
            keep_at(v(2), v(1), v(0), Shape::Sequence.compare()),
            v(5),
            v(4),
            v(3),
        ],
    );
    let term = from_folds(lam(input(), lam(fields(), application)));
    // Bind a single list comparator in the claim for the two filters.
    let left = apply(
        indexed_filter(),
        [
            table(Shape::Number.compare(), v(5)),
            v(2),
            v(1),
            v(0),
            v(6),
            keys(v(5)),
        ],
    );
    let goal = |positions| {
        let right = apply(
            fold_rows(),
            [items(), empty(), keep_at(positions, v(1), v(0), v(6)), v(5)],
        );
        bind(
            Shape::Sequence.compare(),
            pi(
                input(),
                pi(fields(), Term::id_ty(items(), left.clone(), right)),
            ),
        )
    };
    let checked = labelled(name, term, goal(v(2)));
    relabel::check(name, &checked, goal(push(numeral(0), v(2))));
}

// Detect a nonempty second output. Empty input and absent second
// candidates give false. This observer does not use equality or lookup.
fn second_nonempty() -> Term {
    let bit = Term::lam(
        items(),
        induct(
            v(0),
            Term::lam(items(), boolean()),
            [no(), lam([nat(), items(), boolean()], yes())],
        ),
    );
    let head = Term::lam(
        rows(),
        induct(
            v(0),
            Term::lam(rows(), boolean()),
            [
                no(),
                lam([nat(), items(), rows(), boolean()], Term::app(bit, v(2))),
            ],
        ),
    );
    Term::lam(
        rows(),
        induct(
            v(0),
            Term::lam(rows(), boolean()),
            [
                no(),
                lam([nat(), items(), rows(), boolean()], Term::app(head, v(1))),
            ],
        ),
    )
}

#[test]
fn equal_keys_with_distinct_outputs_cannot_roundtrip() {
    let name = "record_duplicate";
    let input = |y| cons(numeral(1), empty(), cons(numeral(1), y, nil()));
    let source = input(literal(&[0]));
    let rebuilt = decode(keys(source.clone()), source.clone());
    let eq = |target| Term::id_ty(rows(), rebuilt.clone(), target);
    let distinction = Term::lam(
        rows(),
        Term::id_ty(boolean(), no(), Term::app(second_nonempty(), v(0))),
    );
    let claim = eq(source);
    let term = Term::lam(
        claim.clone(),
        Term::app(clash(), Term::j(distinction, Term::refl(no()), v(0))),
    );
    let checked = labelled(name, term, denial(claim));
    // The actual readback repeats the first payload, so denying this
    // equality must fail even though both rows have the original key.
    relabel::check(name, &checked, denial(eq(input(empty()))));
}
