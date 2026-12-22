//! Share closed first-order callees without moving any local binders.
//! Only the head of an application can be hoisted. Motives, branch
//! expressions and arguments may refer to arbitrary surrounding binders.
use super::{Result, exhausted};
use verum_common::List;
use verum_proof::proof_checker::{self as kernel, Context, Term};

const MAX_DEFINITIONS: usize = 64;
const MAX_STEPS: usize = 262_144;

fn definitions(root: &Term) -> Result<List<&Term>> {
    let mut defs = List::new();
    let mut stack = List::new();
    stack.push((root, false));
    let mut budget = MAX_STEPS;
    while let Some((node, emit)) = stack.pop() {
        budget = budget
            .checked_sub(1)
            .ok_or_else(|| exhausted("finite sharing work limit"))?;
        if emit {
            if !defs.contains(&node) {
                if defs.len() == MAX_DEFINITIONS {
                    return Err(exhausted("finite sharing definition limit"));
                }
                // Never rebind an open lambda to another function's arguments.
                kernel::infer(&Context::new(), node)?;
                defs.push(node);
            }
            continue;
        }
        match node {
            Term::App(head, arg) => {
                stack.push((arg, false));
                if matches!(**head, Term::Lam(..)) {
                    if defs.contains(&head.as_ref()) {
                        continue;
                    }
                    stack.push((head, true));
                }
                stack.push((head, false));
            }
            Term::Lam(_, body) => stack.push((body, false)),
            Term::Let { value, body } => {
                stack.push((value, false));
                stack.push((body, false));
            }
            Term::Induct {
                scrutinee, cases, ..
            } => {
                stack.push((scrutinee, false));
                for case in cases {
                    stack.push((case, false));
                }
            }
            _ => {}
        }
    }
    Ok(defs)
}

fn bind(mut body: Term, known: &[&Term]) -> Term {
    let mut stack: List<(&mut Term, usize)> = List::new();
    stack.push((&mut body, 0));
    while let Some((term, depth)) = stack.pop() {
        match term {
            Term::App(head, arg) => {
                stack.push((arg, depth));
                if let Some(index) = known.iter().rev().position(|entry| **entry == **head) {
                    **head = Term::var(depth + index);
                } else {
                    stack.push((head, depth));
                }
            }
            Term::Lam(_, body) => stack.push((body, depth + 1)),
            Term::Let { value, body } => {
                stack.push((value, depth));
                stack.push((body, depth + 1));
            }
            Term::Induct {
                scrutinee, cases, ..
            } => {
                stack.push((scrutinee, depth));
                for case in cases {
                    stack.push((case, depth));
                }
            }
            _ => {}
        }
    }
    body
}

pub(super) fn factor(original: Term, ty: Term) -> Result<Term> {
    let defs = definitions(&original)?;
    if defs.is_empty() {
        return Ok(original);
    }
    let mut result = bind(original.clone(), defs.as_slice());
    for (i, def) in defs.iter().enumerate().rev() {
        result = Term::Let {
            value: Box::new(bind((**def).clone(), &defs.as_slice()[..i])),
            body: Box::new(result),
        };
    }
    // Conversion is checked, not inferred from an optimization heuristic.
    let expected = Term::id_ty(ty, original.clone(), result.clone());
    kernel::check(&Context::new(), &Term::refl(original), &expected)?;
    Ok(result)
}
