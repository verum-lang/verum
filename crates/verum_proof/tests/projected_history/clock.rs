//! An independent extension of the projected-history roots. This tests a
//! strict Nat clock. It does not validate the source operators or authorize
//! a concrete owner, fence, transition or release.
use super::{
    Derivation, Release::Reset, T, check, ctor, empty, held, history, induct, invariant, nat, plus,
    positive_predicate, proof, reviewed, state, succ, v, vacant, zero,
};

#[path = "decisions.rs"]
mod decisions;

#[derive(Clone, Copy)]
enum Clock {
    Before,
    AtOrBefore,
}

// Same expiry projection on both constructors, including a vacant state.
fn expiry(s: T) -> T {
    let project = || T::lam(nat(), v(0));
    induct(s, T::lam(state(), nat()), [project(), project()].into())
}

// Truth of the tag, independent of the payload and possible owner value 0.
fn occupied(s: T) -> T {
    let no = T::lam(nat(), empty());
    let yes = T::lam(nat(), T::id_ty(nat(), zero(), zero()));
    induct(s, T::lam(state(), T::universe(0)), [no, yes].into())
}

// now < e := Sigma gap. succ(now + gap) = e. The mutation removes succ.
// No positivity of the expiry is assumed in the definition.
fn live(clock: Clock, now: T, e: T) -> T {
    let sum = plus(v(2), v(0)); // now, e, gap
    let bound = match clock {
        Clock::Before => succ(sum),
        Clock::AtOrBefore => sum,
    };
    let relation = T::lam(
        nat(),
        T::lam(nat(), T::sigma(nat(), T::id_ty(nat(), bound, v(1)))),
    );
    T::app(T::app(relation, now), e)
}

// Under s, X(s), introduce now and a strict clock witness.
fn conclusion() -> T {
    T::pi(
        nat(),
        T::pi(live(Clock::Before, v(0), expiry(v(2))), occupied(v(3))),
    )
}

fn derive_occupancy() -> T {
    // In the vacant case the clock witness transports a Nat inhabitant
    // from a successor to e. Inv then transports it to the empty fiber at 0.
    // Variables in the case body: expiry 3, invariant 2, now 1, witness 0.
    let at_expiry = T::j(positive_predicate(), zero(), T::snd(v(0)));
    let impossible = T::j(positive_predicate(), at_expiry, v(2));
    let branch = |inv, term| {
        T::lam(
            nat(),
            T::lam(
                inv,
                T::lam(nat(), T::lam(live(Clock::Before, v(0), v(2)), term)),
            ),
        )
    };
    let absent = branch(T::id_ty(nat(), v(0), zero()), impossible);
    let present = branch(T::id_ty(nat(), zero(), zero()), T::refl(zero()));
    let motive = T::lam(state(), T::pi(invariant(v(0)), conclusion()));
    let consequence = induct(v(1), motive, [absent, present].into());
    // Supply the existing complete structural induction as a term. There
    // is no Inv premise or external solver status in the closed judgment.
    let established = T::app(T::app(proof(Reset, Derivation::Complete), v(1)), v(0));
    T::lam(
        state(),
        T::lam(
            T::app(history(Reset), v(0)),
            T::app(consequence, established),
        ),
    )
}

// The original reviewed fixture fixes the entire state and history family.
// These independent tails complete the goals before any proof is produced.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct ClockGoals {
    after_state_history: T,
    renewed_state: T,
    after_renewed_history: T,
    after_initial_strict: T,
    after_initial_inclusive: T,
}

#[test]
fn strict_live_requires_a_holder_but_inclusive_admits_the_vacant_origin() {
    let pins = reviewed();
    let goals: ClockGoals =
        serde_json::from_slice(include_bytes!("../fixtures/projected_clock.json")).unwrap();
    let T::Pi(s, scoped) = pins.reset else {
        panic!("expected state binder")
    };
    let T::Pi(reachable, _) = *scoped else {
        panic!("expected indexed history")
    };
    let T::App(family, _) = &pins.reset_path else {
        panic!("expected applied history")
    };
    let approved = T::pi(*s, T::pi(*reachable, goals.after_state_history));
    let renewed = T::sigma(
        T::app((**family).clone(), goals.renewed_state),
        goals.after_renewed_history,
    );
    let strict = T::sigma(pins.reset_path.clone(), goals.after_initial_strict);
    let inclusive = T::sigma(pins.reset_path, goals.after_initial_inclusive);

    let root = T::pi(state(), T::pi(T::app(history(Reset), v(0)), conclusion()));
    check(&approved, root, derive_occupancy(), None);

    // Non-vacuity: init; acquire(0,0,2); renew(0,1,1,3) produces held(4).
    // At now=2 the predecessor gap is 1. Changing only the actual TTL to
    // two cannot yield the independently chosen post-state.
    let one = || succ(zero());
    let two = || succ(one());
    let four = || succ(succ(two()));
    let init = || ctor(history(Reset), 0, [].into());
    let path = |ttl| {
        let args = [vacant(zero()), zero(), zero(), two(), init()];
        let acquire = ctor(history(Reset), 1, args.into());
        let args = [two(), zero(), one(), one(), ttl, acquire];
        ctor(history(Reset), 2, args.into())
    };
    let reached = || {
        T::sigma(
            T::app(history(Reset), held(four())),
            live(Clock::Before, two(), expiry(held(four()))),
        )
    };
    let witness = |ttl| T::pair(path(ttl), T::pair(one(), T::refl(four())));
    check(&renewed, reached(), witness(succ(two())), None);
    check(&renewed, reached(), witness(two()), Some("type_mismatch"));

    // The initial state is reachable. Under <=, now=expiry=gap=0 gives
    // a concrete live witness together with a refutation of occupancy.
    let origin = |clock| {
        let s = vacant(zero());
        T::sigma(
            T::app(history(Reset), s.clone()),
            T::sigma(
                live(clock, zero(), expiry(s.clone())),
                T::pi(occupied(s), empty()),
            ),
        )
    };
    let collision = || {
        T::pair(
            init(),
            T::pair(T::pair(zero(), T::refl(zero())), T::lam(empty(), v(0))),
        )
    };
    check(&inclusive, origin(Clock::AtOrBefore), collision(), None);
    check(
        &strict,
        origin(Clock::Before),
        collision(),
        Some("type_mismatch"),
    );
}
