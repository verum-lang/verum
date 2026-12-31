//! Project a pinned Int plan into a separate mathematical Int experiment.
//! This binds syntax and occurrences. It does not resolve source operators,
//! claim machine arithmetic, attest a CLI run or certify a program.
use super::{Error, Formula, IntOp, List, Op, Plan, Primitive, Result, Serialize, Text};
use sha2::{Digest, Sha256};
use std::{io, sync::OnceLock};
use verum_common::Maybe;
use verum_proof::{
    clause_intent::Sort,
    difference::{Conclusion, Role},
    difference_branch::{self as branch, Atom, Request, Row, Term},
    difference_branch_load as wire,
};

pub mod affine;
mod prefix;
pub mod symbolic;
pub use prefix::{ComponentState, Outcome, PrefixReport};

/// The logical domain is unbounded. The transport and cycle checker have
/// finite encodings. Their limits are not extra premises on the variables.
/// Endpoints are decimal strings to survive consumers using binary64 JSON.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Arithmetic {
    pub domain: &'static str,
    pub encoded_min: &'static str,
    pub encoded_max: &'static str,
    pub range_failure: &'static str,
}

/// Arguments, witnesses, normalized bounds and partial cycle sums use i64.
/// Model differences are compared exactly in i128. Neither a machine-width
/// nor a TypeScript implementation of the source is established here.
pub const ARITHMETIC: Arithmetic = Arithmetic {
    domain: "mathematical_int",
    encoded_min: "-9223372036854775808",
    encoded_max: "9223372036854775807",
    range_failure: "arithmetic_range",
};

/// The reviewing client fixes the arguments and query before dispatch.
/// No mode adds an implicit lower bound on result.
#[derive(Clone, Copy, Debug, Serialize)]
pub enum Query<'a> {
    /// Fix the arguments and require every input premise. The result
    /// coordinate is unconstrained. Check this separately before using a
    /// negative violation result, which can also indicate an excluded input.
    Domain,
    /// One switch per postcondition component in source order. The body
    /// is pinned but excluded. The optional constant is supplied by the
    /// reviewer, not derived from the implementation.
    Contract {
        enabled: &'a [bool],
        differs_from: Option<i64>,
    },
    /// Include the body equation (and selected guard, if present)
    /// and negate just the specified component.
    /// Other postconditions must never become hypotheses in this mode.
    Violation { slot: usize, component: usize },
}

/// Hash compact JSON by streaming the tuple into a digest. The full plan
/// can include many occurrences and is shared across all selections.
#[derive(Clone)]
struct Manifest(Sha256);

impl io::Write for Manifest {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.update(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Manifest {
    fn prefix(plan: &Plan, arguments: &[i64]) -> Result<Self> {
        let mut prefix = Self::start(plan, "verum-int-plan-signed-projection/1")?;
        prefix.element(arguments)?;
        Ok(prefix)
    }

    fn start(plan: &Plan, tag: &str) -> Result<Self> {
        static CHECKER: OnceLock<[u8; 32]> = OnceLock::new();
        let checker = CHECKER.get_or_init(|| *branch::checker_identity().as_bytes());
        let mut prefix = Self(Sha256::new());
        prefix.0.update(b"[");
        prefix.element(tag)?;
        prefix.element(branch::PROFILE)?;
        prefix.element(ARITHMETIC)?;
        prefix.element(checker)?;
        prefix.element(plan)?;
        Ok(prefix)
    }

    fn element(&mut self, value: impl Serialize) -> Result<()> {
        serde_json::to_writer(&mut *self, &value).map_err(|_| Error::Unsupported)?;
        self.0.update(b",");
        Ok(())
    }

    fn finish(&self, query: impl Serialize) -> Result<[u8; 32]> {
        let mut manifest = self.clone();
        serde_json::to_writer(&mut manifest, &query).map_err(|_| Error::Unsupported)?;
        manifest.0.update(b"]");
        Ok(manifest.0.finalize().into())
    }
}

fn term(op: Op, result: u16) -> Result<Term> {
    match op {
        Op::Integer(IntOp::Param(i)) if i < usize::from(result) => Ok(Term::Var(i as u16)),
        Op::Integer(IntOp::Constant(c)) => Ok(Term::Int(c)),
        Op::Result => Ok(Term::Var(result)),
        _ => Err(Error::Unsupported),
    }
}

fn comparison(cmp: IntOp, x: Term, y: Term) -> Result<Atom> {
    Ok(match cmp {
        IntOp::Eq => Atom::Eq(x, y),
        IntOp::Ne => Atom::Ne(x, y),
        IntOp::Lt => Atom::Lt(x, y),
        IntOp::Le => Atom::Le(x, y),
        IntOp::Gt => Atom::Lt(y, x),
        IntOp::Ge => Atom::Le(y, x),
        _ => return Err(Error::Unsupported),
    })
}

#[derive(Clone, Copy)]
enum Selection {
    Direct(Term),
    Select { guard: Atom, yes: Term, no: Term },
}

// This point profile requires concrete Int values for every argument.
// Decode both arms unconditionally before choosing the active one.
fn selection(formula: &Formula, result: u16) -> Result<Selection> {
    match formula.postfix.as_slice() {
        [rhs] => Ok(Selection::Direct(term(*rhs, result)?)),
        [a, b, Op::Integer(cmp), yes, no, Op::Integer(IntOp::Select)] => Ok(Selection::Select {
            guard: comparison(*cmp, term(*a, result)?, term(*b, result)?)?,
            yes: term(*yes, result)?,
            no: term(*no, result)?,
        }),
        _ => Err(Error::Unsupported),
    }
}

struct Body {
    equation: Atom,
    condition: Maybe<Atom>,
    value: i64,
}

// Restrict both arms to literals and parameters. In this projection the
// receiver fixes every argument before replay, so a single comparison has
// one definite outcome. Never select an arm using the submitted model.
fn select_body(formula: &Formula, result: u16, arguments: &[i64]) -> Result<Body> {
    let value = |operand| match operand {
        Term::Int(k) => Ok(k),
        Term::Var(i) => arguments
            .get(usize::from(i))
            .copied()
            .ok_or(Error::Unsupported),
        _ => Err(Error::Unsupported),
    };
    let (rhs, condition) = match selection(formula, result)? {
        Selection::Direct(value) => (value, None),
        Selection::Select { guard, yes, no } => {
            let holds = match guard {
                Atom::Eq(x, y) => value(x)? == value(y)?,
                Atom::Ne(x, y) => value(x)? != value(y)?,
                Atom::Le(x, y) => value(x)? <= value(y)?,
                Atom::Lt(x, y) => value(x)? < value(y)?,
            };
            if holds {
                (yes, Some(guard))
            } else {
                (no, Some(complement(guard)))
            }
        }
    };
    Ok(Body {
        equation: Atom::Eq(Term::Var(result), rhs),
        condition,
        value: value(rhs)?,
    })
}

// One flat connective, arbitrary parenthesization. Reject nested mixed
// connectives, arithmetic, selection and every unconsumed operand.
fn comparisons(formula: &Formula, result: u16, join: Op) -> Result<List<Atom>> {
    let mut rest = formula.postfix.as_slice();
    let mut atoms = List::new();
    let mut depth = 0usize;
    while let Some((&op, tail)) = rest.split_first() {
        if op == join && depth >= 2 {
            depth -= 1;
            rest = tail;
            continue;
        }
        let [a, b, Op::Integer(cmp), tail @ ..] = rest else {
            return Err(Error::Unsupported);
        };
        let (x, y) = (term(*a, result)?, term(*b, result)?);
        atoms.push(comparison(*cmp, x, y)?);
        depth += 1;
        rest = tail;
    }
    if depth != 1 {
        return Err(Error::Unsupported);
    }
    Ok(atoms)
}

fn complement(atom: Atom) -> Atom {
    match atom {
        Atom::Eq(x, y) => Atom::Ne(x, y),
        Atom::Ne(x, y) => Atom::Eq(x, y),
        Atom::Lt(x, y) => Atom::Le(y, x),
        Atom::Le(x, y) => Atom::Lt(y, x),
    }
}

/// A projection failure prevents dispatch. A packet failure is not a
/// conclusion, even for an independently approved and well-formed query.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayError {
    Projection(Error),
    Packet(wire::Error),
    /// A prefix may end early but cannot extend beyond its first violation,
    /// a rejected input domain or the approved inventory.
    TrailingPacket,
}

struct Component<'a> {
    id: &'a str,
    // Remember unsupported syntax. Even a disabled component must lower
    // for Contract. Violation only translates its own target.
    alternatives: Result<List<Atom>>,
}

impl Component<'_> {
    fn atoms(&self) -> Result<&[Atom]> {
        self.alternatives.as_deref().map_err(|err| *err)
    }
}

fn check_plan(source: &str, approved: &Plan, reported: &Plan) -> Result<u16> {
    approved.check_inventory(source, reported)?;
    integer_domain(approved)
}

fn integer_domain(approved: &Plan) -> Result<u16> {
    let context = &approved.context;
    if approved.schema != "verum-int-plan/2"
        || context.result_type != Primitive::Int
        || context.arithmetic != "source_int_unresolved"
    {
        return Err(Error::Unsupported);
    }
    u16::try_from(context.parameters.len()).map_err(|_| Error::Limit)
}

fn variables(plan: &Plan) -> List<(&str, Sort)> {
    plan.context
        .parameters
        .iter()
        .map(|(name, _)| (name.as_str(), Sort::Int))
        .chain(std::iter::once(("result", Sort::Int)))
        .collect()
}

fn append_requires(approved: &Plan, index: u16, fixed: &mut List<(Text, Atom)>) -> Result<()> {
    let context = &approved.context;
    for (i, f) in context.requires.iter().enumerate() {
        let id = &approved.input_domain.premise_ids[i];
        for (j, a) in comparisons(f, index, Op::And)?.into_iter().enumerate() {
            fixed.push((format!("requires:{id}:{j}").into(), a));
        }
    }
    Ok(())
}

fn deny(id: &str, atoms: &[Atom]) -> List<(Text, Atom)> {
    atoms
        .iter()
        .enumerate()
        .map(|(i, &atom)| (format!("deny:{id}:{i}").into(), complement(atom)))
        .collect()
}

fn fixed_rows(items: &[(Text, Atom)]) -> impl Iterator<Item = Row<'_>> {
    items.iter().map(|(label, atom)| Row {
        label: label.as_str(),
        role: Role::Fixed,
        any: std::slice::from_ref(atom),
    })
}

/// Immutable receiver-side projection of one approved inventory at one set
/// of arguments. Bind again for a different report, domain or argument tuple.
/// Binding alone neither authorizes a query nor establishes a conclusion.
pub struct BoundPlan<'a> {
    plan: &'a Plan,
    arguments: List<i64>,
    variables: List<(&'a str, Sort)>,
    fixed: List<(Text, Atom)>,
    slots: List<List<Component<'a>>>,
    result: Term,
    body: Result<Body>,
    prefix: Manifest,
}

impl<'a> BoundPlan<'a> {
    /// Approval belongs to the receiver. Never take both plans from the sender.
    pub fn bind(
        source: &str,
        approved: &'a Plan,
        reported: &Plan,
        arguments: &[i64],
    ) -> Result<Self> {
        let index = check_plan(source, approved, reported)?;
        let context = &approved.context;
        if context
            .parameters
            .iter()
            .any(|(_, ty)| *ty != Primitive::Int)
        {
            return Err(Error::Unsupported);
        }
        if context.parameters.len() != arguments.len() {
            return Err(Error::WrongType);
        }
        let result = Term::Var(index);
        let mut fixed = List::new();
        for (i, &value) in arguments.iter().enumerate() {
            fixed.push((
                format!("param:{i}").into(),
                Atom::Eq(Term::Var(i as u16), Term::Int(value)),
            ));
        }
        append_requires(approved, index, &mut fixed)?;
        let slots = approved
            .ensures
            .iter()
            .map(|slot| {
                slot.conjuncts
                    .iter()
                    .map(|part| Component {
                        id: part.id.as_str(),
                        alternatives: comparisons(&part.formula, index, Op::Or),
                    })
                    .collect()
            })
            .collect();
        let body = select_body(&context.result_equals, index, arguments);

        Ok(Self {
            plan: approved,
            arguments: arguments.iter().copied().collect(),
            variables: variables(approved),
            fixed,
            slots,
            result,
            body,
            prefix: Manifest::prefix(approved, arguments)?,
        })
    }

    /// Replay a saved packet against this independent binding and the
    /// receiver's choice of query. The file selects neither. Sat/Unsat
    /// refer only to the selected mathematical Int conjunction, never to
    /// source verification, reachability or completeness of the VC set.
    pub fn replay(
        &self,
        query: Query<'_>,
        bytes: &[u8],
    ) -> std::result::Result<Conclusion, ReplayError> {
        self.with_request(query, |approved| wire::replay(approved, bytes))
            .map_err(ReplayError::Projection)?
            .map_err(ReplayError::Packet)
    }

    /// Supply a request to a serializer or inspect its occurrence mapping.
    /// Rows borrow immutable atoms. Only the selection is local to this call.
    pub fn with_request<R>(
        &self,
        query: Query<'_>,
        receive: impl FnOnce(Request<'_>) -> R,
    ) -> Result<R> {
        let extra;
        let negated;
        let mut rows: List<_> = fixed_rows(self.fixed.as_slice()).collect();
        match query {
            Query::Domain => {}
            Query::Contract {
                enabled,
                differs_from,
            } => {
                let count = self.slots.iter().map(|s| s.len()).sum::<usize>();
                match enabled.len().cmp(&count) {
                    std::cmp::Ordering::Less => return Err(Error::Missing),
                    std::cmp::Ordering::Greater => return Err(Error::ChangedRoot),
                    std::cmp::Ordering::Equal => {}
                }
                for (part, &active) in self.slots.iter().flatten().zip(enabled) {
                    rows.push(Row {
                        label: part.id,
                        role: if active {
                            Role::Enabled
                        } else {
                            Role::Disabled
                        },
                        any: part.atoms()?,
                    });
                }
                if let Some(k) = differs_from {
                    extra = [Atom::Ne(self.result, Term::Int(k))];
                    rows.push(Row {
                        label: "denial",
                        role: Role::Fixed,
                        any: &extra,
                    });
                }
            }
            Query::Violation { slot, component } => {
                let target = self
                    .slots
                    .get(slot)
                    .and_then(|s| s.get(component))
                    .ok_or(Error::Missing)?;
                let body = self.body.as_ref().map_err(|e| *e)?;
                rows.push(Row {
                    label: "body",
                    role: Role::Fixed,
                    any: std::slice::from_ref(&body.equation),
                });
                if let Some(condition) = &body.condition {
                    rows.push(Row {
                        label: "body:condition",
                        role: Role::Fixed,
                        any: std::slice::from_ref(condition),
                    });
                }
                negated = deny(target.id, target.atoms()?);
                rows.extend(fixed_rows(negated.as_slice()));
            }
        }
        Ok(receive(Request {
            source_manifest_sha256: self.prefix.finish(query)?,
            variables: self.variables.as_slice(),
            rows: rows.as_slice(),
        }))
    }
}
