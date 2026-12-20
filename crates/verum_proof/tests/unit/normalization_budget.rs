//! Exhaustion is operational failure, even for a well-typed, terminating term.
use super::*;
use proptest::prelude::*;
proptest! {
    #[test]
    fn exhausted_head_budget_never_returns_a_partial_normal_form(level in 0u32..10000) {
        let term=Term::app(Term::lam(Term::universe(level+1),Term::var(0)),Term::universe(level));
        let context=Context::new();
        let conversion=context.conversion();
        let expected=infer(&context,&term).unwrap();
        for fuel in 0..3 {
            prop_assert_eq!(conversion.whnf_fuel(term.clone(),fuel),Err(CheckError::FuelExhausted));
        }
        let (reduced,remaining)=conversion.whnf_fuel(term,3).unwrap();
        prop_assert_eq!(remaining,0);
        prop_assert_eq!(&reduced,&Term::universe(level));
        prop_assert_eq!(infer(&context,&reduced).unwrap(),expected);
    }
}

fn local(value: Term, body: Term) -> Term {
    Term::Let {
        value: Box::new(value),
        body: Box::new(body),
    }
}

#[test]
fn demanded_let_shares_its_head_and_its_fuel() {
    let ctx = Context::new();
    let u = Term::universe(1);
    let identity = Term::lam(u.clone(), Term::var(0));
    let delayed = Term::app(Term::lam(Term::pi(u.clone(), u), Term::var(0)), identity);
    let twice = local(
        delayed.clone(),
        Term::app(Term::var(0), Term::app(Term::var(0), Term::universe(0))),
    );
    assert_eq!(infer(&ctx, &twice).unwrap(), Term::universe(1));
    let c = ctx.conversion();
    assert_eq!(
        c.whnf_fuel(twice.clone(), 8),
        Err(CheckError::FuelExhausted)
    );
    assert_eq!(c.whnf_fuel(twice, 9).unwrap(), (Term::universe(0), 0));
    // The binding is never demanded on this path.
    assert_eq!(
        c.whnf_fuel(local(delayed, Term::universe(0)), 2).unwrap(),
        (Term::universe(0), 0)
    );
}

#[test]
fn head_reduction_distinguishes_context_telescope_and_local_binders() {
    let ty = Term::universe(1);
    // A, Alias = A, B. B belongs to the telescope, outside Context.
    let ctx = Context::new()
        .extend(ty.clone())
        .define(ty.clone(), &Term::var(0));
    let c = ctx.conversion().under(1);
    // let x = Alias in let y = B in let z = x in z
    let alias = local(
        Term::var(1),
        local(Term::var(1), local(Term::var(1), Term::var(0))),
    );
    assert_eq!(c.whnf(alias).unwrap(), Term::var(2));
    // A captured variable in a residual lambda must not be confused with
    // either its argument or an intervening local.
    let closure = local(
        Term::var(0),
        local(
            Term::lam(ty.clone(), Term::var(1)),
            local(Term::var(3), Term::var(1)),
        ),
    );
    assert_eq!(c.whnf(closure).unwrap(), Term::lam(ty, Term::var(1)));
}

#[test]
fn reifying_a_stuck_shared_head_charges_before_copying() {
    // f : A → A → A and x : A are open. Every successive definition
    // applies f to two occurrences of its immediate predecessor.
    let chain = |steps| {
        (1..=steps).rev().fold(Term::var(0), |body, index| {
            let step = Term::app(Term::app(Term::var(index), Term::var(0)), Term::var(0));
            local(step, body)
        })
    };
    let ctx = Context::new();
    let c = ctx.conversion().under(2);
    let step = Term::app(Term::app(Term::var(1), Term::var(0)), Term::var(0));
    let twice = Term::app(Term::app(Term::var(1), step.clone()), step);
    assert_eq!(c.whnf(chain(2)).unwrap(), twice);
    assert_eq!(c.whnf_fuel(chain(32), 1024), Err(CheckError::FuelExhausted));
}
