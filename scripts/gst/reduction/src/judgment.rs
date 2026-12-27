//! Reconstruct the entire closed target from the segment tables, separately
//! from the source parser and the proof. No evaluation on the host supplies
//! evidence that the predicate holds or that any particular owner refutes it.
use crate::{Error, Result, encode::Column, reference::Reference};
use verum_common::Maybe;
use verum_proof::proof_checker::{DataConstructor, Level, Term};
use verum_source_proof::finite::boolean;

fn data(hash: &str, offset: usize, name: &str, count: usize) -> Term {
    Term::Data {
        name: format!("source:{hash}:{offset}:{name}"),
        level: Level::Concrete(0),
        indices: Default::default(),
        constructors: (0..count)
            .map(|_| DataConstructor {
                fields: Default::default(),
                indices: Default::default(),
            })
            .collect(),
    }
}

pub(super) fn value(domain: &Term, constructor: usize) -> Term {
    Term::Construct {
        data: Box::new(domain.clone()),
        constructor,
        args: Default::default(),
    }
}

pub(super) fn truth(b: bool) -> Term {
    value(&boolean(), usize::from(b))
}

fn cases(arg: Term, ty: &Term, result: Term, branches: impl IntoIterator<Item = Term>) -> Term {
    Term::Induct {
        scrutinee: Box::new(arg),
        motive: Box::new(Term::lam(ty.clone(), result)),
        cases: branches.into_iter().collect(),
    }
}

fn choose(c: Term, yes: Term, no: Term) -> Term {
    cases(c, &boolean(), boolean(), [no, yes])
}

fn neg(a: Term) -> Term {
    choose(a, truth(false), truth(true))
}

fn and(a: Term, b: Term) -> Term {
    choose(a, b, truth(false))
}

fn or(a: Term, b: Term) -> Term {
    choose(a, truth(true), b)
}

pub(super) fn bind(value: Term, body: Term) -> Term {
    Term::Let {
        value: Box::new(value),
        body: Box::new(body),
    }
}

fn compare(hash: &str, owner: &Term, depth: usize, columns: &[Column]) -> Term {
    columns
        .iter()
        .map(|col| {
            let cell = data(hash, col.offset, &col.name, col.atoms.len());
            let read = cases(
                Term::var(depth),
                owner,
                cell.clone(),
                col.values.iter().map(|atom| {
                    let index = col
                        .atoms
                        .binary_search(atom)
                        .expect("alphabet contains each input");
                    value(&cell, index)
                }),
            );
            // One arm per constructor. The scrutinee remains the full unreduced
            // table lookup, even for a table whose entries all coincide.
            cases(
                read,
                &cell,
                boolean(),
                col.atoms.iter().map(|tag| truth(*tag == col.target)),
            )
        })
        .reduce(and)
        .unwrap_or_else(|| truth(true))
}

pub(super) struct Goal {
    pub function: Term,
    pub function_type: Term,
    pub statement: Term,
}

impl Reference<'_> {
    pub fn goal(&self, hash: &str, counterexample: Maybe<usize>) -> Result<Goal> {
        let owner = data(hash, self.owner_offset, "Owner", self.slots.len());
        let v = Term::var;
        // At the tail expression the six lexical bindings (5..0) are
        // present, kept, required, agrees, full, survives.
        let exact = choose(v(4), v(0), neg(v(0)));
        let allowed = or(
            neg(truth(self.decided)),
            and(
                and(
                    and(truth(self.observed), neg(truth(self.field_only))),
                    or(neg(v(3)), v(0)),
                ),
                or(neg(v(0)), v(1)),
            ),
        );
        let locals = [
            cases(
                v(0),
                &owner,
                boolean(),
                self.slots.iter().map(|s| truth(s.output.is_some())),
            ),
            cases(
                v(1),
                &owner,
                boolean(),
                self.slots.iter().map(|s| truth(s.retained)),
            ),
            cases(
                v(2),
                &owner,
                boolean(),
                (0..self.slots.len()).map(|i| truth(Some(i) == self.anchor)),
            ),
            compare(hash, &owner, 3, &self.columns.as_slice()[..self.projected]),
            compare(hash, &owner, 4, &self.columns.as_slice()[self.projected..]),
            and(v(4), or(neg(truth(self.observed)), v(1))),
        ];
        let body = locals
            .into_iter()
            .rev()
            .fold(and(exact, allowed), |acc, x| bind(x, acc));
        let function = Term::lam(owner.clone(), body.clone());
        let function_type = Term::pi(owner.clone(), boolean());
        // No preconditions, one postcondition "ensures result".
        let post = bind(body, and(truth(true), v(0)));
        let predicate = Term::lam(owner.clone(), choose(truth(true), post, truth(true)));
        let statement = match counterexample {
            None => bind(
                predicate,
                Term::pi(
                    owner,
                    Term::id_ty(boolean(), Term::app(v(1), v(0)), truth(true)),
                ),
            ),
            Some(i) if i < self.slots.len() => Term::id_ty(
                boolean(),
                bind(predicate, Term::app(v(0), value(&owner, i))),
                truth(false),
            ),
            Some(_) => return Err(Error::EvidenceMismatch),
        };
        Ok(Goal {
            function,
            function_type,
            statement,
        })
    }
}
