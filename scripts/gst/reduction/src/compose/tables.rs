//! Compress tables by naming repeated nullary constructors locally.
//! The owner index, table order and number of arms are preserved. In
//! particular, an all-equal column is still an elimination over every owner.
use crate::{Error, Result, judgment::bind};
use verum_common::List;
use verum_proof::proof_checker::{Level, Term};

fn enumeration(term: &Term) -> bool {
    matches!(term, Term::Data { level: Level::Concrete(_), indices, constructors, .. }
        if indices.is_empty() && constructors.iter().all(|c| c.fields.is_empty() && c.indices.is_empty()))
}

fn table(term: &mut Term) -> bool {
    let Term::Induct {
        scrutinee,
        motive,
        cases,
    } = term
    else {
        return false;
    };
    let (Term::Var(owner), Term::Lam(domain, codomain)) = (scrutinee.as_mut(), motive.as_ref())
    else {
        return false;
    };
    if cases.len() < 2 || !enumeration(domain) || !enumeration(codomain) {
        return false;
    }
    let Term::Data { constructors, .. } = codomain.as_ref() else {
        return false;
    };
    let mut counts: List<_> = constructors.iter().map(|_| 0usize).collect();
    for arm in cases.iter() {
        let Term::Construct {
            data,
            constructor,
            args,
        } = arm
        else {
            return false;
        };
        if data != codomain || !args.is_empty() || *constructor >= counts.len() {
            return false;
        }
        counts[*constructor] += 1;
    }
    // Only the scrutinee is open. Inserting k bindings shifts it by k.
    // A binding is introduced for each repeated constructor in tag order.
    let k = counts.iter().filter(|&&n| n > 1).count();
    if k == 0 {
        return true;
    }
    let mut definitions = List::new();
    let refs: List<_> = counts
        .iter()
        .enumerate()
        .map(|(i, &n)| {
            if n <= 1 {
                None
            } else {
                definitions.push(crate::judgment::value(codomain, i));
                Some(k - definitions.len())
            }
        })
        .collect();
    *owner += k;
    for arm in cases {
        if let Term::Construct { constructor, .. } = arm
            && let Some(index) = refs[*constructor]
        {
            *arm = Term::var(index);
        }
    }
    let body = std::mem::replace(term, Term::var(0));
    *term = definitions
        .into_iter()
        .rev()
        .fold(body, |body, v| bind(v, body));
    true
}

pub(super) fn share(predicate: &mut Term, proof: &mut Term) -> Result<()> {
    // Only positive proofs bind the local predicate. The counterexample
    // proof is already closed and checked separately at its concrete owner.
    if let Term::Let { value, .. } = proof
        && value.as_ref() != predicate
    {
        return Err(Error::EvidenceMismatch);
    }
    // These nodes come from the independently reconstructed finite goal.
    // Visit only the predicate grammar. Never descend into a data type.
    let mut pending = List::new();
    pending.push(&mut *predicate);
    while let Some(node) = pending.pop() {
        if table(node) {
            continue;
        }
        match node {
            Term::Lam(_, body) => pending.push(body.as_mut()),
            Term::Let { value, body } => {
                pending.push(body.as_mut());
                pending.push(value.as_mut());
            }
            Term::Induct {
                scrutinee, cases, ..
            } => {
                pending.push(scrutinee.as_mut());
                pending.extend(cases.iter_mut());
            }
            _ => {}
        }
    }
    if let Term::Let { value, .. } = proof {
        **value = predicate.clone();
    }
    Ok(())
}
