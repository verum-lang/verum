//! T6162. Epoch projection of GST's assignment fence. P indexes pending
//! grants and C indexes completions by (sender, current grant). The trace
//! explicitly permits issue, completion and retries in either state. Only
//! pending grants can be reissued. No transition monotonicity is assumed.
//!
//! The scheduler still has to implement the trace, including the enabled
//! increment and atomic check at completion. Actor, revision, expiry, durable
//! receipt identity and progress are outside this projection.
#![cfg(unix)]

mod gst_support;
use gst_support::{check, reject_pi};
use std::{env, path::PathBuf};
use verum_proof::{admission::ReplayOutcome, process, proof_checker::Term};
use verum_source_proof::{PROFILE, SourceOutcome};

const NAME: &str = "issued_sender";
const LAW: &str = r#"
public theorem issued_sender(
    G:Type, E:Type, epoch:fn(G)->E, bump:fn(E)->E,
    enabled:fn(E)->Type, before:fn(E,E)->Type,
    raises:fn<i:meta E>(enabled(i))->before(i,bump(i)),
    chain:fn<i:meta E,j:meta E,k:meta E>(before(i,j),before(j,k))->before(i,k),
    strict:fn<i:meta E,out:meta Type>(before(i,i))->out,
    old:G, fresh:G, sender:G, active:G,
    can:enabled(epoch(old)), initial:Path<E>(epoch(fresh),bump(epoch(old))),
    trace:fn<P:meta fn(G)->Type,C:meta fn(G,G)->Type>(
        P(fresh),
        fn<x:meta G,y:meta G>(P(x),enabled(epoch(x)),Path<E>(epoch(y),bump(epoch(x))))->P(y),
        fn<t:meta G,g:meta G>(P(g),Path<E>(epoch(t),epoch(g)))->C(t,g),
        fn<x:meta G>(P(x))->P(x),
        fn<t:meta G,g:meta G>(C(t,g))->C(t,g)
    )->C(sender,active)
): exists newer:before(epoch(old),epoch(sender)).
    forall out:Type. forall same:Path<E>(epoch(old),epoch(sender)). out
proof {
    have base: before(epoch(old),epoch(fresh))
        by rewrite(initial), exact(raises(epoch(old),can));
    have advance: forall x:G. forall y:G. before(epoch(old),epoch(x)) implies
        enabled(epoch(x)) implies (epoch(y) == bump(epoch(x))) implies
        before(epoch(old),epoch(y))
        by intro(x,y,ih,ok,eq), rewrite(eq),
            exact(chain(epoch(old),epoch(x),bump(epoch(x)),ih,raises(epoch(x),ok)));
    have finish: forall t:G. forall g:G. before(epoch(old),epoch(g)) implies
        (epoch(t) == epoch(g)) implies before(epoch(old),epoch(t))
        by intro(t,g,ih,eq), rewrite(eq), exact(ih);
    have later: before(epoch(old),epoch(sender))
        by exact(trace(|x:G| before(epoch(old),epoch(x)),
            |t:G| |g:G| before(epoch(old),epoch(t)),base,advance,finish,
            |x:G| |h:before(epoch(old),epoch(x))| h,
            |t:G| |g:G| |h:before(epoch(old),epoch(t))| h));
    have clash: forall out:Type. forall same:Path<E>(epoch(old),epoch(sender)).
        before(epoch(old),epoch(sender)) implies out
        by intro(out,same), rewrite(same), intro(h), exact(strict(epoch(sender),out,h));
    exact((later,|out:Type| |same:Path<E>(epoch(old),epoch(sender))| clash(out,same,later)));
}
"#;

// In the telescope G, E, epoch, before, old, sender and active have offsets
// 15, 14, 13, 10, 6, 4 and 3. The Sigma and the output type add two binders.
fn conclusion(sender: usize) -> Term {
    let v = Term::var;
    let epoch = |grant: usize, depth: usize| Term::app(v(13 + depth), v(grant + depth));
    let later = Term::app(Term::app(v(10), epoch(6, 0)), epoch(sender, 0));
    let same = Term::id_ty(v(16), epoch(6, 2), epoch(sender, 2));
    Term::sigma(later, Term::pi(Term::universe(0), Term::pi(same, v(1))))
}

#[test]
fn reissue_protects_the_sender_epoch_through_completion_and_retries() {
    let report = check(PROFILE, NAME, LAW, SourceOutcome::Verified);
    assert_eq!(report.telescope.len(), 16);
    assert_eq!(report.conclusion, Some(conclusion(4)));
    let mut judgment = report.judgment.unwrap();
    let worker = env::var_os("VERUM_NATIVE_WORKER")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_verum-source-replay")));
    let valid = process::replay(&worker, &serde_json::to_vec(&judgment).unwrap());
    assert_eq!(
        valid.outcome,
        ReplayOutcome::Accepted,
        "{:?}",
        valid.diagnostic
    );
    assert!(valid.worker.unwrap().installed.is_some());

    // Keep the original term, change both the statement and the claim.
    // Grant equality is not definitional, even when the two epochs coincide.
    judgment.statement = report
        .telescope
        .iter()
        .rev()
        .fold(conclusion(3), |body, binder| {
            Term::pi(binder.domain.clone(), body)
        });
    judgment.certificate.claimed_type = judgment.statement.clone();
    let forged = process::replay(&worker, &serde_json::to_vec(&judgment).unwrap());
    assert_eq!(forged.outcome, ReplayOutcome::Rejected);
    assert_eq!(forged.diagnostic.unwrap().code, "type_mismatch");
}

#[test]
fn reissue_cannot_reuse_an_epoch_or_exchange_roles_on_completion_or_retry() {
    for (old, new) in [
        ("P(fresh),", "P(old),"),
        ("enabled(epoch(x)),Path", "enabled(epoch(old)),Path"),
        ("epoch(y),bump(epoch(x))", "epoch(y),epoch(x)"),
        ("epoch(t),epoch(g)))->C", "epoch(g),epoch(g)))->C"),
        ("(C(t,g))->C(t,g)", "(C(t,g))->C(g,t)"),
        ("C(sender,active)", "C(active,sender)"),
    ] {
        reject_pi(NAME, LAW, old, new);
    }
}
