//! T6831. Bound-zero and endpoint lemmas for arbitrary Nat, with no host numeral search.
//! Mask coverage is a finite test inventory. It does not establish source correspondence.
#[path = "support/inductives.rs"]
#[allow(dead_code)]
mod fixtures;

#[cfg(feature = "process")]
#[path = "support/supervised.rs"]
mod supervised;

use fixtures::{certificate, ctor, induct, nat, succ, zero};
use verum_proof::{
    admission::{self, Judgment, PROFILE, ReplayOutcome},
    proof_checker::{DataConstructor, DataField, Level, Term as T},
    proof_checker_nbe,
};

fn v(i: usize) -> T {
    T::var(i)
}

fn empty() -> T {
    T::Data {
        name: "Empty".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [].into(),
    }
}

fn equals_zero(d: T) -> T {
    T::id_ty(nat(), d, zero())
}

// LE(0, r) = Id(0, 0), LE(succ d, 0) = Empty,
// LE(succ d, succ r) = LE(d, r). The kernel checks both recursors.
fn le(d: T, r: T) -> T {
    let family = || T::pi(nat(), T::universe(0));
    let base = T::lam(nat(), equals_zero(zero()));
    // Locals d, outer IH, right, predecessor of right, inner IH.
    let next = T::lam(nat(), T::lam(T::universe(0), T::app(v(3), v(1))));
    let right = induct(v(0), T::lam(nat(), T::universe(0)), [empty(), next].into());
    let step = T::lam(nat(), T::lam(family(), T::lam(nat(), right)));
    T::app(induct(d, T::lam(nat(), family()), [base, step].into()), r)
}

// In context d : Nat, with a closed right endpoint.
fn conclusion(r: T) -> T {
    T::pi(le(v(0), r), equals_zero(v(1)))
}

fn le_zero() -> T {
    let base = T::lam(equals_zero(zero()), T::refl(zero()));
    // In the successor case LE(succ d, 0) reduces to Empty. Eliminate
    // that witness, with d under the IH, the witness and the motive binder.
    let absurd = T::lam(empty(), equals_zero(succ(v(3))));
    let impossible = T::lam(empty(), induct(v(0), absurd, [].into()));
    let step = T::lam(nat(), T::lam(conclusion(zero()), impossible));
    let motive = T::lam(nat(), conclusion(zero()));
    T::lam(nat(), induct(v(0), motive, [base, step].into()))
}

fn check(statement: T, term: T, expected: ReplayOutcome) {
    let certificate = certificate(term, statement.clone());
    if expected == ReplayOutcome::Rejected {
        // Admission stops at the first error. Require a genuine refusal
        // from the independent normalizer too, excluding resource failures.
        let err = proof_checker_nbe::verify_certificate(&certificate).unwrap_err();
        assert_eq!(admission::classify_check_failure(&err).0, expected);
    }
    let encoded = serde_json::to_vec(&Judgment {
        profile: PROFILE.into(),
        statement: statement.clone(),
        certificate,
    })
    .unwrap();
    let report = admission::replay(&encoded);
    assert!(report.is_consistent(), "{report:?}");
    assert_eq!(report.checker, admission::checker_identity());
    assert_eq!(report.outcome, expected, "{report:?}");
    #[cfg(feature = "process")]
    supervised::check(&statement, &encoded, &report);
    if expected == ReplayOutcome::Rejected {
        assert_eq!(report.diagnostic.unwrap().stage, "substitution");
    }
}

#[test]
fn zero_upper_bound_forces_zero_for_every_natural() {
    use ReplayOutcome::{Accepted, Rejected};
    check(T::pi(nat(), conclusion(zero())), le_zero(), Accepted);

    // Incompatible with the fixed negative goal d != 0, for arbitrary d.
    let denied = T::pi(equals_zero(v(1)), empty());
    let conflict = T::pi(
        nat(),
        T::pi(le(v(0), zero()), T::pi(denied.clone(), empty())),
    );
    let equality = T::app(T::app(le_zero(), v(2)), v(1));
    let body = T::lam(denied, T::app(v(0), equality));
    let proof = T::lam(nat(), T::lam(le(v(0), zero()), body));
    check(conflict, proof, Accepted);

    // Weaken only the removable bound to 1. Do not change the fixed goal.
    let one = || succ(zero());
    check(T::pi(nat(), conclusion(one())), le_zero(), Rejected);

    // An actual countermodel, not an inference from rejection. At d = 1,
    // transport LE(1, 1) along 1 = 0 into the empty fiber LE(1, 0).
    let row = T::sigma(le(v(0), one()), T::pi(equals_zero(v(1)), empty()));
    let motive = T::lam(nat(), le(one(), v(0)));
    let absurd = T::j(motive, T::refl(zero()), v(0));
    let distinct = T::lam(equals_zero(one()), absurd);
    let witness = T::pair(one(), T::pair(T::refl(zero()), distinct));
    check(T::sigma(nat(), row), witness, Accepted);
}

fn equal(a: T, b: T) -> T {
    T::id_ty(nat(), a, b)
}

// The order of alternatives and the direction of identity are independent.
// The conclusion is always d = lo, even when the input states lo = d.
#[derive(Clone, Copy)]
struct Hit {
    high_first: bool,
    reversed: bool,
}

impl Hit {
    fn equation(self, d: T, end: T) -> T {
        if self.reversed {
            equal(end, d)
        } else {
            equal(d, end)
        }
    }

    fn ordered(self, low: T, high: T) -> [T; 2] {
        if self.high_first {
            [high, low]
        } else {
            [low, high]
        }
    }

    fn choice(self, d: T, lo: T, hi: T) -> T {
        let left = self.equation(d.clone(), lo);
        let right = self.equation(d, hi);
        Self::alternatives(self.ordered(left, right))
    }

    fn alternatives(fields: [T; 2]) -> T {
        T::Data {
            name: "Choice".into(),
            level: Level::Concrete(0),
            indices: [].into(),
            constructors: fields
                .map(|ty| DataConstructor {
                    fields: [DataField::Value(Box::new(ty))].into(),
                    indices: [].into(),
                })
                .into_iter()
                .collect(),
        }
    }

    // Given the innermost equality witness, produce d = end. The endpoint
    // index includes that witness. For end = d, derive symmetry by J.
    fn forward(self, end: usize) -> T {
        if self.reversed {
            let motive = T::lam(nat(), equal(v(0), v(end + 1)));
            T::j(motive, T::refl(v(end)), v(0))
        } else {
            v(0)
        }
    }

    fn equal_endpoint_proof(self) -> T {
        // Locals t, d, hit. Both constructors carry the same equation.
        let branch = T::lam(self.equation(v(1), v(2)), self.forward(3));
        let motive = T::lam(self.choice(v(1), v(2), v(2)), equal(v(2), v(3)));
        let body = induct(v(0), motive, [branch.clone(), branch].into());
        let hit = self.choice(v(0), v(1), v(1));
        T::lam(nat(), T::lam(nat(), T::lam(hit, body)))
    }

    // For arbitrary lo and hi, hi not <= lo is an explicit premise.
    // The concrete application below must supply its own checked proof.
    fn statement(self) -> T {
        let hit = self.choice(v(1), v(4), v(3));
        let result = T::pi(hit, equal(v(2), v(5)));
        let bounded = T::pi(nat(), T::pi(le(v(0), v(3)), result));
        let separated = T::pi(le(v(0), v(1)), empty());
        T::pi(nat(), T::pi(nat(), T::pi(separated, bounded)))
    }

    fn proof(self) -> T {
        // At each branch the newest variable is the equality p. Starting
        // with the oldest: lo, hi, separated, d, bound, hit, p.
        let low = T::lam(self.equation(v(2), v(5)), self.forward(6));
        // d = hi transports d <= lo to hi <= lo, contradicting separation.
        let carried = T::j(T::lam(nat(), le(v(0), v(7))), v(2), self.forward(5));
        let absurd = T::app(v(4), carried);
        let motive = T::lam(empty(), equal(v(4), v(7)));
        let impossible = induct(absurd, motive, [].into());
        let high = T::lam(self.equation(v(2), v(4)), impossible);
        let motive = T::lam(self.choice(v(2), v(5), v(4)), equal(v(3), v(6)));
        let body = induct(v(0), motive, self.ordered(low, high).into());
        let domains = [
            nat(),
            nat(),
            T::pi(le(v(0), v(1)), empty()),
            nat(),
            le(v(0), v(3)),
            self.choice(v(1), v(4), v(3)),
        ];
        domains.into_iter().rev().fold(body, |b, ty| T::lam(ty, b))
    }
}

#[test]
fn endpoint_choice_needs_the_bound_at_the_lower_endpoint() {
    use ReplayOutcome::{Accepted, Rejected};
    let lo = || succ(succ(zero()));
    let hi = || (0..30).fold(zero(), |n, _| succ(n));
    // LE(30, 2) reduces to Empty. No premise remains after specialization.
    let separated = || T::lam(empty(), v(0));
    for high_first in [false, true] {
        for reversed in [false, true] {
            let hit = Hit {
                high_first,
                reversed,
            };
            check(hit.statement(), hit.proof(), Accepted);
            let proof = [lo(), hi(), separated()]
                .into_iter()
                .fold(hit.proof(), T::app);
            let bounded = T::pi(
                le(v(0), lo()),
                T::pi(hit.choice(v(1), lo(), hi()), equal(v(2), lo())),
            );
            check(T::pi(nat(), bounded), proof.clone(), Accepted);

            // Keep d arbitrary and remove just d <= lo.
            let unbounded = T::pi(hit.choice(v(0), lo(), hi()), equal(v(1), lo()));
            check(T::pi(nat(), unbounded), proof, Rejected);

            // Independently exhibit d = hi and deny hi = lo. Transporting
            // separation along that equality would refute LE(lo, lo).
            let denial = T::pi(equal(v(1), lo()), empty());
            let row = T::sigma(hit.choice(v(0), lo(), hi()), denial);
            let tag = if high_first { 0 } else { 1 };
            let endpoint = ctor(hit.choice(hi(), lo(), hi()), tag, [T::refl(hi())].into());
            let motive = T::lam(nat(), T::pi(le(v(0), lo()), empty()));
            let contradiction = T::app(T::j(motive, separated(), v(0)), T::refl(zero()));
            let distinct = T::lam(equal(hi(), lo()), contradiction);
            let witness = T::pair(hi(), T::pair(endpoint, distinct));
            check(T::sigma(nat(), row), witness, Accepted);
        }
    }
}

#[test]
fn coincident_endpoints_need_only_the_choice() {
    use ReplayOutcome::{Accepted, Rejected};
    for reversed in [false, true] {
        let form = Hit {
            high_first: false,
            reversed,
        };
        // For arbitrary t and d, without either upper bound.
        let hit = form.choice(v(0), v(1), v(1));
        let claim = T::pi(nat(), T::pi(nat(), T::pi(hit, equal(v(1), v(2)))));
        check(claim, form.equal_endpoint_proof(), Accepted);
        let missing = T::pi(nat(), T::pi(nat(), equal(v(0), v(1))));
        check(missing, form.equal_endpoint_proof(), Rejected);
    }

    // Without Choice, even both bounds allow d = 0 at t = r = 30.
    // A path 0 = 30 would transport LE(0, 0) into LE(30, 0) = Empty.
    let end = || (0..30).fold(zero(), |n, _| succ(n));
    let denied = T::pi(equal(v(2), end()), empty());
    let row = T::sigma(le(v(0), end()), T::sigma(le(v(1), end()), denied));
    let motive = T::lam(nat(), le(v(0), zero()));
    let absurd = T::j(motive, T::refl(zero()), v(0));
    let distinct = T::lam(equal(zero(), end()), absurd);
    let bounds = T::pair(T::refl(zero()), T::pair(T::refl(zero()), distinct));
    check(T::sigma(nat(), row), T::pair(zero(), bounds), Accepted);
}

fn numeral(n: u8) -> T {
    (0..n).fold(zero(), |k, _| succ(k))
}

// min(0,r) = min(succ t,0) = 0. At two successors, apply succ to
// the outer IH at the predecessor of the right argument.
fn minimum(t: T, r: T) -> T {
    let family = || T::pi(nat(), nat());
    let base = T::lam(nat(), zero());
    let next = T::lam(nat(), T::lam(nat(), succ(T::app(v(3), v(1)))));
    let right = induct(v(0), T::lam(nat(), nat()), [zero(), next].into());
    let step = T::lam(nat(), T::lam(family(), T::lam(nat(), right)));
    T::app(induct(t, T::lam(nat(), family()), [base, step].into()), r)
}

const A: u8 = 1;
const B: u8 = 2;
const C: u8 = 4;

#[derive(Clone, Copy)]
struct Grant {
    t: u8,
    r: u8,
}

impl Grant {
    fn minimum(self) -> T {
        minimum(numeral(self.t), numeral(self.r))
    }

    fn hit(self, d: T) -> T {
        let form = Hit {
            high_first: false,
            reversed: false,
        };
        form.choice(d, numeral(self.t), numeral(self.r))
    }

    // In context d : Nat. Each selected conjunct binds a witness, in
    // A,B,C order, before the fixed denial and evidence of 1 <= t.
    fn row(self, mask: u8) -> T {
        let d = v(mask.count_ones() as usize);
        let denied = T::pi(equal(d, self.minimum()), empty());
        self.labels(mask, T::sigma(denied, le(succ(zero()), numeral(self.t))))
    }

    fn labels(self, mask: u8, mut row: T) -> T {
        assert!(mask <= (A | B | C));
        let mut depth = mask.count_ones() as usize;
        for label in [C, B, A] {
            if mask & label == 0 {
                continue;
            }
            depth -= 1;
            let assertion = match label {
                A => le(v(depth), numeral(self.t)),
                B => le(v(depth), numeral(self.r)),
                C => self.hit(v(depth)),
                _ => unreachable!(),
            };
            row = T::sigma(assertion, row);
        }
        row
    }

    // Comparisons here only choose proof terms. The independently built
    // row requires every inequality, branch equation and transport to type.
    fn witness(self, mask: u8, d: u8) -> T {
        let yes = || T::refl(zero());
        let fiber = if d < self.t && d < self.r {
            le(v(0), numeral(d))
        } else {
            le(numeral(d), v(0))
        };
        let impossible = T::j(T::lam(nat(), fiber), yes(), v(0));
        let denial = T::lam(equal(numeral(d), self.minimum()), impossible);
        self.label_witness(mask, d, T::pair(denial, yes()))
    }

    fn label_witness(self, mask: u8, d: u8, mut row: T) -> T {
        if mask & C != 0 {
            let tag = if d == self.t { 0 } else { 1 };
            let choice = ctor(self.hit(numeral(d)), tag, [T::refl(numeral(d))].into());
            row = T::pair(choice, row);
        }
        for label in [B, A] {
            if mask & label != 0 {
                row = T::pair(T::refl(zero()), row);
            }
        }
        T::pair(numeral(d), row)
    }

    // Identical body to the existential SAT query. Changing polarity
    // introduces no new assumptions or restrictions on d.
    fn conflict(self, mask: u8) -> T {
        T::pi(nat(), T::pi(self.row(mask), empty()))
    }

    fn refutation(self, mask: u8) -> T {
        // In context d, row, extract exactly the selected A,B,C in order.
        let mut tail = v(0);
        let [a, b, c] = [A, B, C].map(|bit| {
            if mask & bit == 0 {
                return None;
            }
            let field = T::fst(tail.clone());
            tail = T::snd(tail.clone());
            Some(field)
        });
        let denial = T::fst(tail);
        let hit = Hit {
            high_first: self.t > self.r,
            reversed: false,
        };
        // Comparisons choose a derivation, never an axiom. Each branch
        // must produce d = min(t,r) by conversion at the final application.
        let equality = if self.r == 0 {
            T::app(T::app(le_zero(), v(1)), b.expect("missing zero bound"))
        } else if self.t == self.r {
            [numeral(self.t), v(1), c.expect("missing choice")]
                .into_iter()
                .fold(hit.equal_endpoint_proof(), T::app)
        } else {
            let (lo, hi, bound) = if hit.high_first {
                (self.r, self.t, b)
            } else {
                (self.t, self.r, a)
            };
            // LE(hi,lo) must reduce to Empty in order to type this argument.
            let separation = T::lam(empty(), v(0));
            [
                numeral(lo),
                numeral(hi),
                separation,
                v(1),
                bound.expect("missing lower endpoint bound"),
                c.expect("missing choice"),
            ]
            .into_iter()
            .fold(hit.proof(), T::app)
        };
        T::lam(nat(), T::lam(self.row(mask), T::app(denial, equality)))
    }
}

#[test]
fn grant_masks_use_the_same_row_for_witnesses_and_refutations() {
    use ReplayOutcome::{Accepted, Rejected};
    let verify = |t, r, lower, core: u8, models: &[(u8, u8)], conflicts: &[u8]| {
        let g = Grant { t, r };
        check(
            equal(g.minimum(), numeral(lower)),
            T::refl(numeral(lower)),
            Accepted,
        );

        // Before adding the denial, all three labels hold together at lower.
        let all = A | B | C;
        let positive = g.labels(all, le(succ(zero()), numeral(t)));
        check(
            T::sigma(nat(), positive),
            g.label_witness(all, lower, T::refl(zero())),
            Accepted,
        );

        // Require a disjoint, exhaustive partition and the exact upward
        // closure of the proposed core. Row identity includes the mask:
        // A and B have equal types at t = r but are separate labels.
        let mut seen = [false; 8];
        let mut record = |mask: u8| {
            let slot = &mut seen[usize::from(mask)];
            assert!(!*slot, "duplicate ({t}, {r}, {mask})");
            *slot = true;
        };
        for &(mask, d) in models {
            record(mask);
            assert_ne!(mask & core, core);
            check(T::sigma(nat(), g.row(mask)), g.witness(mask, d), Accepted);
        }
        for &mask in conflicts {
            record(mask);
            assert_eq!(mask & core, core);
            check(g.conflict(mask), g.refutation(mask), Accepted);
        }
        assert_eq!(seen, [true; 8]);

        // Proofs must not transfer across a dropped core label. SAT follows
        // from the witnesses above, never from failure to check a proof.
        for bit in [A, B, C] {
            if core & bit != 0 {
                let smaller = core ^ bit;
                assert!(models.iter().any(|&(mask, _)| mask == smaller));
                check(g.conflict(smaller), g.refutation(core), Rejected);
            }
        }
    };
    verify(
        30,
        2,
        2,
        B | C,
        &[(0, 0), (1, 0), (2, 0), (3, 0), (4, 30), (5, 30)],
        &[6, 7],
    );
    verify(
        2,
        30,
        2,
        A | C,
        &[(0, 0), (1, 0), (2, 0), (3, 0), (4, 30), (6, 30)],
        &[5, 7],
    );
    verify(
        30,
        30,
        30,
        C,
        &[(0, 0), (1, 0), (2, 0), (3, 0)],
        &[4, 5, 6, 7],
    );
    verify(
        30,
        0,
        0,
        B,
        &[(0, 1), (1, 1), (4, 30), (5, 30)],
        &[2, 3, 6, 7],
    );

    let g = Grant { t: 30, r: 2 };
    check(
        equal(g.minimum(), numeral(30)),
        T::refl(numeral(30)),
        Rejected,
    );
    // Respectively violate denial, A, B, C, and the fixed positive t.
    let swapped = Grant { t: 2, r: 30 };
    let invalid = Grant { t: 0, r: 2 };
    for (grant, mask, d) in [
        (g, 0, 2),
        (swapped, A | C, 30),
        (g, B | C, 30),
        (g, C, 1),
        (invalid, 0, 1),
    ] {
        check(
            T::sigma(nat(), grant.row(mask)),
            grant.witness(mask, d),
            Rejected,
        );
    }
}

// Canonical signed model. Constructor 0 carries n; constructor 1 carries
// the predecessor of the magnitude, hence -(n+1). No second zero.
// No equation identifying this type with a source or machine Int is used.
fn signed() -> T {
    let branch = || DataConstructor {
        fields: [DataField::Value(Box::new(nat()))].into(),
        indices: [].into(),
    };
    T::Data {
        name: "Signed".into(),
        level: Level::Concrete(0),
        indices: [].into(),
        constructors: [branch(), branch()].into(),
    }
}

fn of_nat(n: T) -> T {
    ctor(signed(), 0, [n].into())
}

fn neg_succ(n: T) -> T {
    ctor(signed(), 1, [n].into())
}

// A closed order, defined for both signs on both sides. In each inner
// case the locals are the left payload, right operand, right payload.
fn signed_le(left: T, right: T) -> T {
    let branch = |nonnegative, negative| {
        let cases = [T::lam(nat(), nonnegative), T::lam(nat(), negative)];
        let body = induct(v(0), T::lam(signed(), T::universe(0)), cases.into());
        T::lam(nat(), T::lam(signed(), body))
    };
    let nn = branch(le(v(2), v(0)), empty());
    let neg = branch(equals_zero(zero()), le(v(0), v(2)));
    let motive = T::lam(signed(), T::pi(signed(), T::universe(0)));
    T::app(induct(left, motive, [nn, neg].into()), right)
}

const N: u8 = 8;

fn signed_hit(d: T) -> T {
    Hit::alternatives([
        T::id_ty(signed(), d.clone(), of_nat(numeral(30))),
        T::id_ty(signed(), d, of_nat(zero())),
    ])
}

fn positive_t() -> T {
    signed_le(of_nat(succ(zero())), of_nat(numeral(30)))
}

// In context d : Signed. Only the fixed endpoints t=30, r=0 are
// nonnegative by construction. Compute min on their Nat payloads.
fn signed_row(mask: u8) -> T {
    let d = v(mask.count_ones() as usize);
    let endpoint = of_nat(minimum(numeral(30), zero()));
    let denial = T::pi(T::id_ty(signed(), d, endpoint), empty());
    signed_labels(mask, T::sigma(denial, positive_t()))
}

fn signed_labels(mask: u8, mut row: T) -> T {
    assert_eq!(mask & !(B | C | N), 0);
    if mask & N != 0 {
        let index = (mask & (B | C)).count_ones() as usize;
        row = T::sigma(signed_le(of_nat(zero()), v(index)), row);
    }
    if mask & C != 0 {
        row = T::sigma(signed_hit(v(usize::from(mask & B != 0))), row);
    }
    if mask & B != 0 {
        row = T::sigma(signed_le(v(0), of_nat(zero())), row);
    }
    row
}

// For every signed d, B and N force d=0, contradicting the fixed denial.
fn signed_conflict() -> T {
    let family = || T::lam(signed(), signed_row(B | N));
    // Locals in either branch: d, payload, row. Transfer payload = 0
    // through the nonnegative constructor. A negative d violates N.
    let eq = T::app(T::app(le_zero(), v(1)), T::fst(v(0)));
    let lift = T::lam(nat(), T::id_ty(signed(), of_nat(v(2)), of_nat(v(0))));
    let carried = T::j(lift, T::refl(of_nat(v(1))), eq);
    let denial = T::fst(T::snd(T::snd(v(0))));
    let nn = T::app(family(), of_nat(v(0)));
    let neg = T::app(family(), neg_succ(v(0)));
    let nn_case = T::lam(nat(), T::lam(nn, T::app(denial, carried)));
    let neg_case = T::lam(nat(), T::lam(neg, T::fst(T::snd(v(0)))));
    let motive = T::lam(signed(), T::pi(signed_row(B | N), empty()));
    T::lam(signed(), induct(v(0), motive, [nn_case, neg_case].into()))
}

// An equality d = 0 transports the given order witness into Empty.
fn one_label_row(d: T, label: T, fiber: T) -> T {
    let absurd = T::j(T::lam(signed(), fiber), T::refl(zero()), v(0));
    let deny = T::lam(T::id_ty(signed(), d, of_nat(zero())), absurd);
    T::pair(label, T::pair(deny, T::refl(zero())))
}

#[test]
fn negative_one_breaks_the_zero_bound_without_nonnegativity() {
    use ReplayOutcome::{Accepted, Rejected};
    let models = |mask| T::sigma(signed(), signed_row(mask));
    let conflict = |mask| T::pi(signed(), T::pi(signed_row(mask), empty()));
    check(conflict(B | N), signed_conflict(), Accepted);
    let minus_one = neg_succ(zero());
    let plus_one = of_nat(succ(zero()));
    // A hypothetical equality transports reflexive order into the empty
    // fiber 0 <= -1 or 1 <= 0, respectively.
    let left = signed_le(v(0), minus_one.clone());
    let right = signed_le(plus_one.clone(), v(0));
    for (mask, other, d, fiber) in [(B, N, minus_one, left), (N, B, plus_one, right)] {
        let row = one_label_row(d.clone(), T::refl(zero()), fiber);
        let witness = T::pair(d, row.clone());
        check(models(mask), witness.clone(), Accepted);
        check(models(other), witness, Rejected);
        check(models(mask), T::pair(zero(), row), Rejected);
        check(conflict(mask), signed_conflict(), Rejected);
    }
}

// C is the ordered choice d = 30 or d = 0. The first equation
// transports B to 30 <= 0. The second contradicts the fixed denial.
// No branch assumes that d is nonnegative.
fn signed_endpoint_conflict() -> T {
    // Locals within each case: d, row, equation.
    let bound = T::fst(v(1));
    let transport = T::lam(signed(), signed_le(v(0), of_nat(zero())));
    let high = T::lam(
        T::id_ty(signed(), v(1), of_nat(numeral(30))),
        T::j(transport, bound, v(0)),
    );
    let denial = T::fst(T::snd(T::snd(v(1))));
    let low = T::lam(
        T::id_ty(signed(), v(1), of_nat(zero())),
        T::app(denial, v(0)),
    );
    let motive = T::lam(signed_hit(v(1)), empty());
    let cases = induct(T::fst(T::snd(v(0))), motive, [high, low].into());
    T::lam(signed(), T::lam(signed_row(B | C), cases))
}

#[test]
fn signed_endpoint_core_preserves_the_order_of_alternatives() {
    use ReplayOutcome::{Accepted, Rejected};
    let models = |mask| T::sigma(signed(), signed_row(mask));
    let conflict = |mask| T::pi(signed(), T::pi(signed_row(mask), empty()));
    let hit = |d: T, tag| ctor(signed_hit(d.clone()), tag, [T::refl(d)].into());
    let yes = || T::refl(zero());
    let positive = |tag| {
        let row = T::pair(yes(), T::pair(hit(of_nat(zero()), tag), yes()));
        T::pair(of_nat(zero()), row)
    };
    let both = T::sigma(signed(), signed_labels(B | C, positive_t()));
    check(both.clone(), positive(1), Accepted);
    check(both, positive(0), Rejected);
    check(conflict(B | C), signed_endpoint_conflict(), Accepted);

    // Drop B. The left endpoint witnesses C. Transport 1 <= 30
    // along a hypothetical 30 = 0 into the empty fiber 1 <= 0.
    let without_b = |tag| {
        let d = of_nat(numeral(30));
        let fiber = signed_le(of_nat(succ(zero())), v(0));
        let row = one_label_row(d.clone(), hit(d.clone(), tag), fiber);
        T::pair(d, row)
    };
    check(models(C), without_b(0), Accepted);
    check(models(C), without_b(1), Rejected);

    // Drop C. A negative signed witness cannot inhabit the Nat carrier.
    let d = neg_succ(zero());
    let row = one_label_row(d.clone(), yes(), signed_le(v(0), d.clone()));
    check(models(B), T::pair(d.clone(), row.clone()), Accepted);
    check(models(B), T::pair(zero(), row.clone()), Rejected);
    let natural = T::sigma(nat(), Grant { t: 30, r: 0 }.row(B));
    check(natural, T::pair(d, row), Rejected);
    for mask in [B, C, B | N] {
        check(conflict(mask), signed_endpoint_conflict(), Rejected);
    }
}

#[test]
fn zero_satisfies_both_bounds_without_denial() {
    use ReplayOutcome::{Accepted, Rejected};
    // The target binds d before B. Under B, d is variable 1 in N.
    let bound = signed_le(v(0), of_nat(zero()));
    let nonnegative = signed_le(of_nat(zero()), v(1));
    let row = T::sigma(bound, T::sigma(nonnegative, positive_t()));
    assert_eq!(row, signed_labels(B | N, positive_t()));
    let target = T::sigma(signed(), row);

    let yes = || T::refl(zero());
    let fields = T::pair(yes(), T::pair(yes(), yes()));
    check(
        target.clone(),
        T::pair(of_nat(zero()), fields.clone()),
        Accepted,
    );
    // Change only d to -1. B still holds, but N now reduces to Empty.
    check(target, T::pair(neg_succ(zero()), fields), Rejected);
}
