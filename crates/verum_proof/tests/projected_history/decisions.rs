//! T6832. Occupancy erasure for two predicates at the same snapshot.
//! Owner and token are raw Nat slots. History fixes the tag and expiry only.
use super::{Clock, derive_occupancy, expiry, live, occupied};
use crate::{
    Release::Reset, T, check, ctor, empty, history, nat, reviewed, state, v, vacant, zero,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Write,
    Renew,
}

// In the common telescope the variables from oldest to newest are
// s, history, now, owner, fence, req_owner, req_fence, T. Quantifying T
// means the equivalence holds for *any* unchanged extra requirement.
// It gives no proof of validity for a particular TTL.
fn reduced(op: Use, d: usize) -> T {
    let owner = T::id_ty(nat(), v(4 + d), v(2 + d));
    // Under the owner equality, the two fence slots have shifted by one.
    let token = T::id_ty(nat(), v(3 + d + 1), v(1 + d + 1));
    let before = live(Clock::Before, v(5 + d + 2), expiry(v(7 + d + 2)));
    let rest = match op {
        Use::Write => before,
        Use::Renew => T::sigma(before, v(d + 3)),
    };
    T::sigma(owner, T::sigma(token, rest))
}

fn original(op: Use, d: usize) -> T {
    T::sigma(occupied(v(7 + d)), reduced(op, d + 1))
}

fn equivalence(op: Use, d: usize) -> T {
    T::sigma(
        T::pi(original(op, d), reduced(op, d + 1)),
        T::pi(reduced(op, d + 1), original(op, d + 2)),
    )
}

fn binding(bind: fn(T, T) -> T, body: T) -> T {
    let inner = bind(T::universe(0), body);
    let inputs = (0..5).fold(inner, |acc, _| bind(nat(), acc));
    bind(state(), bind(T::app(history(Reset), v(0)), inputs))
}

fn target() -> T {
    binding(T::pi, T::sigma(equivalence(Use::Write, 0), equivalence(Use::Renew, 1)))
}

enum Body {
    Correct,
    WrongClock(Use),
    CopyFrom(Use),
}

fn derivation(body: Body) -> T {
    // Derive once at this precise s, history and now, with the complete
    // Reset proof. Both reverse directions consume the same local theorem.
    let here = T::app(T::app(T::app(derive_occupancy(), v(7)), v(6)), v(5));
    let prove = |op| {
        let tail = T::snd(T::snd(v(0)));
        let wrong_clock = matches!(&body, Body::WrongClock(wrong) if *wrong == op);
        let clock = match (op, wrong_clock) {
            (Use::Write, false) => tail,
            (Use::Renew, false) => T::fst(tail),
            (Use::Write, true) => T::fst(v(0)), // owner equality is not time
            (Use::Renew, true) => T::snd(tail), // nor is TTL evidence
        };
        let tag = T::app(v(1), clock);
        // Only the Let binder is new at the domains. A checked pair's
        // second term is checked after substitution, outside the first binder.
        T::pair(
            T::lam(original(op, 1), T::snd(v(0))),
            T::lam(reduced(op, 1), T::pair(tag, v(0))),
        )
    };
    let pair = match &body {
        Body::CopyFrom(op) => T::pair(prove(*op), prove(*op)),
        _ => T::pair(prove(Use::Write), prove(Use::Renew)),
    };
    binding(
        T::lam,
        T::Let {
            value: Box::new(here),
            body: Box::new(pair),
        },
    )
}

fn matching_zero_slots() -> T {
    let matched = || T::id_ty(nat(), zero(), zero());
    T::sigma(matched(), matched())
}

// Raw owner=0 and fence=0 match a request for (0,0) even at a vacant
// origin. Equality against an Option owner would already check the tag.
fn release_guard(with_tag: bool) -> T {
    if with_tag {
        T::sigma(occupied(vacant(zero())), matching_zero_slots())
    } else {
        matching_zero_slots()
    }
}

fn violation(with_tag: bool) -> T {
    T::sigma(
        T::app(history(Reset), vacant(zero())),
        T::sigma(matching_zero_slots(), T::pi(release_guard(with_tag), empty())),
    )
}

fn collision(with_tag: bool) -> T {
    let init = ctor(history(Reset), 0, [].into());
    let eq = || T::refl(zero());
    let contradiction = T::lam(release_guard(with_tag), T::fst(v(0)));
    T::pair(init, T::pair(T::pair(eq(), eq()), contradiction))
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Decisions {
    after_state_history: T,
    after_initial_tagged: T,
    after_initial_raw: T,
}

#[test]
fn write_and_renew_share_the_strict_clock_but_release_has_none() {
    let pins = reviewed();
    let tails: Decisions =
        serde_json::from_slice(include_bytes!("../fixtures/projected_decisions.json")).unwrap();
    let T::Pi(s, scoped) = pins.reset else { panic!("expected state") };
    let T::Pi(prior, _) = *scoped else { panic!("expected history") };
    let approved = T::pi(*s, T::pi(*prior, tails.after_state_history));
    let tagged = T::sigma(pins.reset_path.clone(), tails.after_initial_tagged);
    let raw = T::sigma(pins.reset_path, tails.after_initial_raw);

    check(&approved, target(), derivation(Body::Correct), None);
    for bad in [Use::Write, Use::Renew] {
        check(
            &approved,
            target(),
            derivation(Body::WrongClock(bad)),
            Some("domain_mismatch"),
        );
        // Both predicates contain a clock. Only renewal keeps the additional
        // requirement. Reusing the other pair of functions changes the domain.
        check(
            &approved,
            target(),
            derivation(Body::CopyFrom(bad)),
            Some("type_mismatch"),
        );
    }
    check(&tagged, violation(true), collision(true), None);
    check(&raw, violation(false), collision(false), Some("type_mismatch"));
}

// Nothing in the State index can distinguish two traces with the same
// occupancy and expiry. Bind a particular trace separately by identity.
#[test]
fn projected_expiry_does_not_identify_the_transition_or_its_inputs() {
    use crate::{held, succ};
    let pins = reviewed();
    let super::ClockGoals { renewed_state, .. } =
        serde_json::from_slice(include_bytes!("../fixtures/projected_clock.json")).unwrap();
    let T::App(family, origin) = pins.reset_path else { panic!("expected history") };
    let approved_state = T::app((*family).clone(), renewed_state);
    let one = || succ(zero());
    let two = || succ(one());
    let three = || succ(two());
    // Independently fix init; acquire(0,0,2); renew(0,1,1,3).
    let init = ctor((*family).clone(), 0, [].into());
    let acquire = ctor(
        (*family).clone(),
        1,
        [*origin, zero(), zero(), two(), init].into(),
    );
    let renewal = ctor(
        *family,
        2,
        [two(), zero(), one(), one(), three(), acquire].into(),
    );
    let approved_exact = T::id_ty(approved_state.clone(), renewal.clone(), renewal);

    let snapshot = || T::app(history(Reset), held(succ(three())));
    let prefix = || {
        let initial = ctor(history(Reset), 0, [].into());
        let args = [vacant(zero()), zero(), zero(), two(), initial];
        ctor(history(Reset), 1, args.into())
    };
    let renew = |now, ttl| {
        let args = [two(), zero(), one(), now, ttl, prefix()];
        ctor(history(Reset), 2, args.into())
    };
    let reference = renew(one(), three());
    let same_trace = T::id_ty(snapshot(), reference.clone(), reference.clone());
    check(&approved_state, snapshot(), reference.clone(), None);
    check(&approved_exact, same_trace.clone(), T::refl(reference), None);

    // The projection allows acquire even while held. This does not imply
    // that the full lock protocol admits that request.
    let grant = ctor(
        history(Reset),
        1,
        [held(two()), zero(), one(), three(), prefix()].into(),
    );
    for candidate in [grant, renew(two(), two())] {
        check(&approved_state, snapshot(), candidate.clone(), None);
        check(
            &approved_exact,
            same_trace.clone(),
            T::refl(candidate),
            Some("type_mismatch"),
        );
    }
    // A refusal preserves held(2), and changing just TTL produces held(3).
    let refused = ctor(
        history(Reset),
        5,
        [held(two()), zero(), one(), one(), three(), prefix()].into(),
    );
    for candidate in [refused, renew(one(), two())] {
        check(&approved_state, snapshot(), candidate, Some("type_mismatch"));
    }
}

#[test]
fn successful_release_needs_a_held_predecessor_even_when_the_expiry_is_zero() {
    let pins = reviewed();
    let initial = || ctor(history(Reset), 0, [].into());
    let reached = || T::app(history(Reset), vacant(zero()));
    // The denial constructor permits vacancy and preserves it.
    let args = [vacant(zero()), zero(), zero(), initial()];
    check(
        &pins.reset_path,
        reached(),
        ctor(history(Reset), 6, args.into()),
        None,
    );
    // The success constructor also produces vacant(0), but its recursive
    // argument must inhabit History(held(0)). The origin cannot fill it.
    let args = [zero(), zero(), zero(), initial()];
    check(
        &pins.reset_path,
        reached(),
        ctor(history(Reset), 3, args.into()),
        Some("type_mismatch"),
    );
}

// T6831. At a projected vacant state, O,F,L,T can all hold while H fails.
// This tests one model of the weakened background, not core minimality,
// source correspondence, eligibility of an operation, or a TTL upper bound.
#[test]
fn retained_expiry_allows_a_reduced_renewal_that_the_tag_refutes() {
    use crate::{Release::Retain, path, succ};

    let one = || succ(zero());
    let two = || succ(one());
    let ttl = || live(Clock::Before, zero(), two()); // T instantiated at 0 < 2
    let ground = || {
        let owner = T::id_ty(nat(), zero(), zero());
        let fence = T::id_ty(nat(), one(), one());
        let clock = live(Clock::Before, zero(), one());
        T::sigma(owner, T::sigma(fence, T::sigma(clock, ttl())))
    };
    // Independently require a history of vacant(1), the four positive
    // premises and a refutation of the five-premise guard at that state.
    let tail = || T::sigma(ground(), T::pi(T::sigma(empty(), ground()), empty()));
    let pins = reviewed();
    for (release, pin, error) in [
        (Retain, pins.retained_violation, None),
        (Reset, pins.reset_violation, Some("type_mismatch")),
    ] {
        let T::Sigma(reached, _) = pin else {
            panic!("expected indexed history")
        };
        let approved = T::sigma(*reached, tail());
        let state_at_release = || vacant(one());
        let root = T::sigma(T::app(history(release), state_at_release()), tail());
        // Specialize both existing guard families, in the exact telescope
        // order. Conversion must recover the concrete types pinned above.
        let trace = || path(release, one());
        let at = |predicate| {
            let body = T::lam(T::universe(0), predicate);
            let args = (0..5).fold(body, |b, _| T::lam(nat(), b));
            let family = T::lam(state(), T::lam(T::app(history(release), v(0)), args));
            [
                state_at_release(),
                trace(),
                zero(),
                zero(),
                one(),
                zero(),
                one(),
                ttl(),
            ]
            .into_iter()
            .fold(family, T::app)
        };
        let strict = T::pair(zero(), T::refl(one()));
        let positive = T::pair(one(), T::refl(two()));
        let matches = T::pair(T::refl(one()), T::pair(strict, positive));
        let row = T::pair(T::refl(zero()), matches);
        let establish = T::app(T::lam(at(reduced(Use::Renew, 0)), v(0)), row);
        let deny = T::lam(at(original(Use::Renew, 0)), T::fst(v(0)));
        let witness = T::pair(trace(), T::pair(establish, deny));
        check(&approved, root, witness, error);
    }
}
