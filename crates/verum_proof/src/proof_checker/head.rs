//! Weak head reduction for the explicit-substitution checker.
//!
//! A local definition is a delayed substitution. Its value lives in the
//! context *before* the binding and is reduced at most once per demand chain.
//! Beta reduction still substitutes syntax. No values or equivalence results
//! are imported from the other checker.
use super::{
    CheckError, Conversion, DataField, Term, any_subterm, contains_free_by, shift_up, subst,
};
use crate::binders::binding_slot;
use std::cell::Cell;

// A stuck head may still contain a local in several arguments. Reifying
// those occurrences naively can turn a linear sequence of definitions into
// an exponential neutral tree. Pay for additional copies *before* cloning.
fn instantiate(body: Term, value: &Term, fuel: &mut usize) -> Result<Term, CheckError> {
    let uses = Cell::new(0usize);
    contains_free_by(&body, 0, &|index| {
        if index == 0 {
            uses.set(uses.get() + 1);
        }
        false
    });
    let extra = uses.get().saturating_sub(1);
    if extra > 0 {
        let remaining = Cell::new(*fuel);
        if any_subterm(value, 0, &|_, _| {
            let Some(next) = remaining.get().checked_sub(extra) else {
                return true;
            };
            remaining.set(next);
            false
        }) {
            return Err(CheckError::FuelExhausted);
        }
        *fuel = remaining.get();
    }
    Ok(subst(body, 0, value))
}

enum Definition {
    Pending(Box<Term>),
    Head(Box<Term>),
}

impl Definition {
    fn value(&self) -> &Term {
        match self {
            Self::Pending(value) | Self::Head(value) => value,
        }
    }
}

/// Every push consumes one unit of the same head-reduction budget. Unwinding
/// a stuck eliminator reconstructs syntax without starting another reduction.
enum Frame {
    LeaveLet,
    Restore(Vec<Definition>),
    Apply(Box<Term>),
    First,
    Second,
    Induct(Box<Term>, Vec<Term>),
    Declaration(Box<Term>, Box<Term>, Vec<Term>),
    J(Box<Term>, Box<Term>),
    IdElim(Box<Term>, Box<Term>),
}

impl Conversion<'_> {
    /// Exhaustion is operational failure. A partially reduced term must never
    /// become a negative conversion or type-checking verdict.
    pub(super) fn whnf_fuel(
        &self,
        mut term: Term,
        mut fuel: usize,
    ) -> Result<(Term, usize), CheckError> {
        let mut locals: Vec<Definition> = Vec::new();
        let mut frames = Vec::new();
        'reduce: loop {
            fuel = fuel.checked_sub(1).ok_or(CheckError::FuelExhausted)?;
            match term {
                Term::Let { value, body } => {
                    locals.push(Definition::Pending(value));
                    frames.push(Frame::LeaveLet);
                    term = *body;
                    continue;
                }
                Term::Var(index) => {
                    if let Some(slot) = binding_slot(locals.len(), index) {
                        match &locals[slot] {
                            Definition::Head(value) => {
                                term = shift_up((**value).clone(), index + 1, 0)
                            }
                            Definition::Pending(_) => {
                                // Hide both this binding and all newer bindings
                                // while reducing its right-hand side.
                                let newer = locals.split_off(slot + 1);
                                let Some(Definition::Pending(value)) = locals.pop() else {
                                    unreachable!("pending definition at slot")
                                };
                                frames.push(Frame::Restore(newer));
                                term = *value;
                                continue;
                            }
                        }
                    } else {
                        let depth = self.binders + locals.len();
                        if let Some(value) = index
                            .checked_sub(depth)
                            .and_then(|relative| self.context.definition_under(relative, depth))
                        {
                            term = value;
                            continue;
                        }
                    }
                }
                Term::App(f, x) => {
                    frames.push(Frame::Apply(x));
                    term = *f;
                    continue;
                }
                Term::Fst(pair) => {
                    frames.push(Frame::First);
                    term = *pair;
                    continue;
                }
                Term::Snd(pair) => {
                    frames.push(Frame::Second);
                    term = *pair;
                    continue;
                }
                Term::Induct {
                    scrutinee,
                    motive,
                    cases,
                } => {
                    frames.push(Frame::Induct(motive, cases));
                    term = *scrutinee;
                    continue;
                }
                Term::J {
                    motive,
                    base,
                    scrutinee,
                } => {
                    frames.push(Frame::J(motive, base));
                    term = *scrutinee;
                    continue;
                }
                Term::IdElim {
                    motive,
                    base,
                    scrutinee,
                } => {
                    frames.push(Frame::IdElim(motive, base));
                    term = *scrutinee;
                    continue;
                }
                _ => {}
            }

            while let Some(frame) = frames.pop() {
                match frame {
                    Frame::LeaveLet => {
                        // Only the residual head escapes this scope. In particular,
                        // discarded branches never receive copies of definitions.
                        let definition = locals.pop().expect("matching let scope");
                        term = instantiate(term, definition.value(), &mut fuel)?;
                    }
                    Frame::Restore(mut newer) => {
                        let shift = newer.len() + 1;
                        locals.push(Definition::Head(Box::new(term.clone())));
                        locals.append(&mut newer);
                        term = shift_up(term, shift, 0);
                    }
                    Frame::Apply(x) => {
                        if let Term::Lam(_, body) = term {
                            term = instantiate(*body, &x, &mut fuel)?;
                            continue 'reduce;
                        }
                        term = Term::App(Box::new(term), x);
                    }
                    Frame::First => {
                        if let Term::Pair(first, _) = term {
                            term = *first;
                            continue 'reduce;
                        }
                        term = Term::Fst(Box::new(term));
                    }
                    Frame::Second => {
                        if let Term::Pair(_, second) = term {
                            term = *second;
                            continue 'reduce;
                        }
                        term = Term::Snd(Box::new(term));
                    }
                    Frame::Induct(motive, cases) => {
                        if let Term::Construct { data, .. } = &term {
                            let declaration = (**data).clone();
                            frames.push(Frame::Declaration(Box::new(term), motive, cases));
                            term = declaration;
                            continue 'reduce;
                        }
                        term = Term::Induct {
                            scrutinee: Box::new(term),
                            motive,
                            cases,
                        };
                    }
                    Frame::Declaration(head, motive, cases) => {
                        if let (
                            Term::Data { constructors, .. },
                            Term::Construct {
                                constructor, args, ..
                            },
                        ) = (&term, &*head)
                            && let (Some(fields), Some(case)) =
                                (constructors.get(*constructor), cases.get(*constructor))
                            && fields.len() == args.len()
                        {
                            let mut result = case.clone();
                            for (field, argument) in fields.iter().zip(args) {
                                result = Term::app(result, argument.clone());
                                if matches!(field, DataField::Recursive | DataField::RecursiveAt(_))
                                {
                                    result = Term::app(
                                        result,
                                        Term::Induct {
                                            scrutinee: Box::new(argument.clone()),
                                            motive: motive.clone(),
                                            cases: cases.clone(),
                                        },
                                    );
                                }
                            }
                            term = result;
                            continue 'reduce;
                        }
                        term = Term::Induct {
                            scrutinee: head,
                            motive,
                            cases,
                        };
                    }
                    Frame::J(motive, base) => {
                        if let Term::Refl(_) = term {
                            term = *base;
                            continue 'reduce;
                        }
                        term = Term::J {
                            motive,
                            base,
                            scrutinee: Box::new(term),
                        };
                    }
                    Frame::IdElim(motive, base) => {
                        if let Term::Refl(_) = term {
                            term = *base;
                            continue 'reduce;
                        }
                        term = Term::IdElim {
                            motive,
                            base,
                            scrutinee: Box::new(term),
                        };
                    }
                }
            }
            return Ok((term, fuel));
        }
    }
}
