//! Normalisation-by-Evaluation (NbE) proof-term checker — second
//! independent algorithmic kernel for #159 differential testing.
//!
//! ## Why a SECOND kernel
//!
//! The existing trusted base [`crate::proof_checker`] does
//! bidirectional type-checking with explicit substitution +
//! weak-head normalisation + structural definitional-equality.
//! Pre-this-module the differential-kernel audit gate (#159 V0)
//! had nothing to differential against — both slots ran the same
//! algorithm.
//!
//! This module ships a STRUCTURALLY DISTINCT algorithm — NbE — that
//! computes the same input/output relation via a different evaluation
//! strategy. Disagreements between the two implementations are bugs
//! in EITHER, surfacing through the audit gate's `Disagreement`
//! verdict.
//!
//! ## NbE in 5 lines
//!
//! Evaluation: `Term × Env → Value`. The semantic domain `Value`
//! has VLam (closure), VPi (closure + domain value), VApp (neutral
//! application), VVar (Levels — level-indexed free vars in
//! readback), VUniverse(n). Closures capture an environment + a
//! term to evaluate when applied.
//!
//! Type-check: bidirectional, but uses NbE internally for
//! normalisation. To check def-eq, evaluate both sides to Values
//! then compare structurally (with η-equivalence for Lam vs neutral).
//!
//! ## Soundness vs the existing kernel
//!
//! The two kernels MUST agree on every closed certificate. Pin
//! tests in this module's tests submodule + the differential audit
//! gate enforce the agreement at CI time. Any disagreement is a
//! bug to be tracked and fixed, never silently accepted.
//!
//! ## Architectural pattern
//!
//! Mirrors the established #159 pattern:
//!   * `proof_checker::infer / check` — Algorithm A (bidirectional +
//!     explicit substitution).
//!   * `proof_checker_nbe::infer / check` — Algorithm B (NbE).
//!   * `differential::run_differential_test_with_verum` — runs both
//!     on a Certificate; agreement classifier reports
//!     `BothAccept` / `BothReject` / `Disagreement` /
//!     `NotYetSelfHosting` (the last unused once this lands).

use crate::binders::binding_slot;
use crate::derivation::{Children, Input, WorkStack, copy_child};
use crate::proof_checker::{CheckError, DataConstructor, DataField, Foundation, Level, Term};
use std::sync::Arc;
use std::{borrow::Cow, future::Future, rc::Rc};

// =============================================================================
// Semantic domain — the load-bearing distinguishing feature of NbE
// =============================================================================

/// Closure capturing an environment + a term body. Used for both
/// `VLam` and `VPi`'s codomain part. Application of a closure
/// extends the captured environment with the argument and evaluates
/// the body.
///
/// **Invariant**: closures are first-class semantic values; readback
/// to a syntactic Lam produces a fresh-de-Bruijn body via [`quote`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Closure {
    /// Environment captured at closure-construction time. Outer-first
    /// (level 0 is the outermost binder).
    pub env: Env,
    /// Body to evaluate when the closure is applied.
    pub body: Arc<Term>,
}

impl Closure {
    // Opening identical closures is redundant. Comparing independent
    // environments with derived equality would traverse shared neutral
    // computations once per path, before conversion can deduplicate them.
    fn same_capture(&self, other: &Self) -> bool {
        self.env.len() == other.env.len()
            && self
                .env
                .iter()
                .zip(&other.env)
                .all(|(a, b)| Arc::ptr_eq(a, b))
            && self.body == other.body
    }

    /// Capture only referenced environment slots, preserving their order and
    /// rebasing free indices. Local field/index telescopes remain untouched.
    /// Unused enclosing proofs must not make two identical closures different
    /// or keep an entire certificate environment alive.
    fn capture(body: &Term, env: &Env, local_binders: usize) -> Self {
        let positions = std::cell::RefCell::new(std::collections::BTreeSet::new());
        crate::proof_checker::contains_free_by(body, local_binders, &|index| {
            if let Some(position) = binding_slot(env.len(), index) {
                positions.borrow_mut().insert(position);
            }
            false // Visit every free occurrence, without short-circuiting.
        });
        let positions: Vec<_> = positions.into_inner().into_iter().collect();
        let body = if positions.len() == env.len() {
            body.clone()
        } else {
            body.clone()
                .map_variables(local_binders, &mut |index, depth| {
                    let Some(position) = index
                        .checked_sub(depth)
                        .and_then(|relative| binding_slot(env.len(), relative))
                    else {
                        return Term::var(index);
                    };
                    let retained = positions
                        .binary_search(&position)
                        .expect("collected free variable");
                    let index =
                        binding_slot(positions.len(), retained).expect("retained environment slot");
                    Term::var(depth + index)
                })
        };
        Self {
            env: positions.iter().map(|index| env[*index].clone()).collect(),
            body: Arc::new(body),
        }
    }

    fn apply_fields(&self, previous: &[Value]) -> Value {
        let mut env = self.env.clone();
        env.extend(previous.iter().cloned().map(Arc::new));
        eval(&self.body, &env)
    }

    /// Apply this closure to a value: extend its environment with
    /// the argument and evaluate the body.
    pub fn apply(&self, arg: Value) -> Value {
        let mut new_env = self.env.clone();
        new_env.push(Arc::new(arg));
        eval(&self.body, &new_env)
    }
}

/// Field domains retain their binding frame until previous constructor
/// arguments are available. Recursive fields are positive by construction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FieldValue {
    Value(Closure),
    Dependent(Closure),
    Recursive,
    RecursiveAt(Vec<Closure>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstructorValue {
    pub fields: Vec<FieldValue>,
    pub indices: Vec<Closure>,
}

impl FieldValue {
    fn domain(&self, previous: &[Value]) -> Option<Value> {
        match self {
            Self::Value(closure) => Some(eval(&closure.body, &closure.env)),
            Self::Dependent(closure) => Some(closure.apply_fields(previous)),
            Self::Recursive | Self::RecursiveAt(_) => None,
        }
    }

    fn recursive_indices(&self, previous: &[Value]) -> Option<Vec<Value>> {
        match self {
            Self::Recursive => Some(Vec::new()),
            Self::RecursiveAt(indices) => {
                Some(indices.iter().map(|c| c.apply_fields(previous)).collect())
            }
            _ => None,
        }
    }
}

/// Semantic value — the result of evaluating a term in an
/// environment. The fundamental data layer of NbE.
///
/// **Distinguishing feature** (vs Term):
///   * `Lam` and `Pi` carry CLOSURES, not raw bodies — capturing
///     the environment at evaluation time gives NbE its compositional
///     evaluation strategy.
///   * `VVar` uses LEVELS (counted from the outside) instead of
///     INDICES (counted from the inside). Levels are stable under
///     binder addition; indices are not. Conversion between the
///     two is the readback function [`quote`]'s primary job.
///   * `VApp` represents NEUTRAL application — `n x` where `n` is a
///     stuck term (e.g. a free variable applied to args).
///     Neutrals can't be reduced further.
/// Structural equality compares representations; use [`def_eq`] for conversion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    VData {
        name: String,
        level: Level,
        indices: Vec<Closure>,
        constructors: Vec<ConstructorValue>,
        arguments: Vec<Value>,
    },
    VConstruct {
        data: Box<Value>,
        constructor: usize,
        args: Vec<Value>,
    },

    /// Universe at the given [`Level`] — concrete or polymorphic.
    /// The carrier shape mirrors `Term::Universe`'s post-    /// universe-polymorphic representation.
    VUniverse(Level),
    /// `Π(x : A). B` as a closure-bearing semantic value.
    VPi {
        /// Domain value (already evaluated).
        domain: Box<Value>,
        /// Codomain closure: applied to a value to compute the body.
        codomain: Closure,
    },
    /// `λ(x : A). body` as a closure-bearing semantic value.
    VLam {
        /// Domain value (already evaluated).
        domain: Box<Value>,
        /// Body closure.
        body: Closure,
    },
    /// Neutral term: a free variable or stuck application that
    /// cannot reduce further.
    VNeutral(Neutral),
    /// `Σ(x : A). B` as a closure-bearing semantic value.
    VSigma {
        /// Domain value (already evaluated).
        domain: Box<Value>,
        /// Codomain closure.
        codomain: Closure,
    },
    /// Pair value `(a, b)`.
    VPair(Box<Value>, Box<Value>),
    /// Identity type `Id(A, a, b)`.
    VId {
        /// Carrier type as a value.
        ty: Box<Value>,
        /// Left endpoint as a value.
        lhs: Box<Value>,
        /// Right endpoint as a value.
        rhs: Box<Value>,
    },
    /// Reflexivity proof `refl(a) : Id(A, a, a)`.
    VRefl(Box<Value>),
}

/// Neutral term — a stuck reduction. Represents level-indexed free
/// variables and applications headed by neutrals.
/// Each elimination shares its immutable operands. Reading a variable that
/// occurs twice in an application keeps the earlier neutral computation shared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Neutral {
    /// An opaque proof of function equality; no reflexivity computation rule.
    NFunExt {
        function_type: Arc<Value>,
        lhs: Arc<Value>,
        rhs: Arc<Value>,
        pointwise: Arc<Value>,
    },
    NInduct {
        scrutinee: Arc<Value>,
        motive: Arc<Value>,
        cases: Arc<[Value]>,
    },

    /// Free variable at the given level. Levels are stable under
    /// binder addition (unlike indices).
    NVar(usize),
    /// Application `n x` where `n` is neutral. Cannot reduce.
    NApp(Arc<Neutral>, Arc<Value>),
    /// Stuck first projection `fst(n)`.
    NFst(Arc<Neutral>),
    /// Stuck second projection `snd(n)`.
    NSnd(Arc<Neutral>),
    /// Stuck path induction — the J scrutinee canonicalised to a
    /// neutral path (free variable, stuck projection, etc.) rather
    /// than a refl, so the β-rule `J(_, h, refl) → h` did not fire.
    NJ {
        /// Motive value `P : Π(_ : A). Universe(_)`.
        motive: Arc<Value>,
        /// Base case `h : P(a)`.
        base: Arc<Value>,
        /// Stuck path scrutinee head.
        scrutinee: Arc<Neutral>,
    },
    /// Stuck based identity induction; the motive also binds the proof.
    NIdElim {
        motive: Arc<Value>,
        base: Arc<Value>,
        scrutinee: Arc<Neutral>,
    },
    /// Soundness gate: a stuck head that is itself a non-function,
    /// non-pair, non-path value (e.g. `Universe(_)` applied to an
    /// argument or projected via `fst`/`snd`).  Wrapping the
    /// offending value here preserves structural distinctness so
    /// `def_eq` does NOT silently equate `App(Universe(MAX), x)`
    /// with `Universe(MAX)`.  The trusted-base type-checker rejects
    /// the offending shapes BEFORE reaching this branch (via
    /// NotAFunction / NotASigma / NotAnIdentity / UniverseOverflow);
    /// adversarial fuzz input may still reach it, and the
    /// stuck-head form keeps the kernel's reject/accept verdicts in
    /// sync with the trusted base.
    NStuck(Arc<Value>),
}

/// Environment — outer-first list of values. Pushed at binder
/// entry (eval extends env on Pi/Lam recursion); read by index
/// during Var evaluation.
// Environment clones share immutable values. A closure may capture earlier
// closures; deep-cloning those graphs makes nested definitions exponential.
pub type Env = Vec<Arc<Value>>;

// =============================================================================
// Eval — Term → Value
// =============================================================================

/// Evaluate a term in an environment.  This is NbE's compositional
/// core — every term reduces to a Value with closures capturing
/// the env state at the binding site.
pub fn eval(term: &Term, env: &Env) -> Value {
    match term {
        Term::FunExt {
            function_type,
            lhs,
            rhs,
            pointwise,
        } => Value::VNeutral(Neutral::NFunExt {
            function_type: Arc::new(eval(function_type, env)),
            lhs: Arc::new(eval(lhs, env)),
            rhs: Arc::new(eval(rhs, env)),
            pointwise: Arc::new(eval(pointwise, env)),
        }),
        Term::Let { value, body } => {
            let mut extended = env.clone();
            extended.push(Arc::new(eval(value, env)));
            eval(body, &extended)
        }

        Term::Data {
            name,
            level,
            indices,
            constructors,
        } => {
            let capture = |t: &Term, binders| Closure::capture(t, env, binders);
            Value::VData {
                name: name.clone(),
                level: level.clone(),
                indices: indices
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| capture(ty, index))
                    .collect(),
                arguments: Vec::new(),
                constructors: constructors
                    .iter()
                    .map(|constructor| ConstructorValue {
                        fields: constructor
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(index, field)| match field {
                                DataField::Value(ty) => FieldValue::Value(capture(ty, 0)),
                                DataField::Dependent(ty) => {
                                    FieldValue::Dependent(capture(ty, index))
                                }
                                DataField::Recursive => FieldValue::Recursive,
                                DataField::RecursiveAt(indices) => FieldValue::RecursiveAt(
                                    indices.iter().map(|ty| capture(ty, index)).collect(),
                                ),
                            })
                            .collect(),
                        indices: constructor
                            .indices
                            .iter()
                            .map(|ty| capture(ty, constructor.fields.len()))
                            .collect(),
                    })
                    .collect(),
            }
        }
        Term::Construct {
            data,
            constructor,
            args,
        } => Value::VConstruct {
            data: Box::new(eval(data, env)),
            constructor: *constructor,
            args: args.iter().map(|t| eval(t, env)).collect(),
        },
        Term::Induct {
            scrutinee,
            motive,
            cases,
        } => apply_induct(
            eval(scrutinee, env),
            eval(motive, env),
            cases.iter().map(|t| eval(t, env)).collect(),
        ),

        Term::Universe(level) => Value::VUniverse(level.clone()),

        Term::Var(i) => match binding_slot(env.len(), *i) {
            Some(slot) => env[slot].as_ref().clone(),
            None => Value::VNeutral(Neutral::NVar(*i)),
        },

        Term::Pi(domain, body) => {
            let dom_val = eval(domain, env);
            Value::VPi {
                domain: Box::new(dom_val),
                codomain: Closure::capture(body, env, 1),
            }
        }

        Term::Lam(domain, body) => {
            let dom_val = eval(domain, env);
            Value::VLam {
                domain: Box::new(dom_val),
                body: Closure::capture(body, env, 1),
            }
        }

        Term::App(f, x) => {
            let f_val = eval(f, env);
            let x_val = eval(x, env);
            apply_value(f_val, x_val)
        }

        Term::Sigma(domain, body) => {
            let dom_val = eval(domain, env);
            Value::VSigma {
                domain: Box::new(dom_val),
                codomain: Closure::capture(body, env, 1),
            }
        }

        Term::Pair(a, b) => Value::VPair(Box::new(eval(a, env)), Box::new(eval(b, env))),

        Term::Fst(p) => apply_fst(eval(p, env)),
        Term::Snd(p) => apply_snd(eval(p, env)),

        Term::Id { ty, lhs, rhs } => Value::VId {
            ty: Box::new(eval(ty, env)),
            lhs: Box::new(eval(lhs, env)),
            rhs: Box::new(eval(rhs, env)),
        },

        Term::Refl(value) => Value::VRefl(Box::new(eval(value, env))),

        Term::J {
            motive,
            base,
            scrutinee,
        } => apply_j(eval(motive, env), eval(base, env), eval(scrutinee, env)),
        Term::IdElim {
            motive,
            base,
            scrutinee,
        } => apply_identity_elim(
            eval(motive, env),
            eval(base, env),
            eval(scrutinee, env),
            true,
        ),
    }
}

/// Structural induction computes only from the constructor's own declaration.
/// Malformed or neutral heads stay distinct instead of choosing a default case.
pub fn apply_induct(scrutinee: Value, motive: Value, cases: Vec<Value>) -> Value {
    if let Value::VConstruct {
        data,
        constructor,
        args,
    } = &scrutinee
    {
        if let Value::VData { constructors, .. } = data.as_ref() {
            if let (Some(fields), Some(case)) =
                (constructors.get(*constructor), cases.get(*constructor))
            {
                if fields.fields.len() == args.len() {
                    let mut result = case.clone();
                    for (field, argument) in fields.fields.iter().zip(args) {
                        result = apply_value(result, argument.clone());
                        if matches!(field, FieldValue::Recursive | FieldValue::RecursiveAt(_)) {
                            // A nested recursor often uses the predecessor but
                            // discards its induction hypothesis. Forcing that
                            // argument would traverse every discarded subtree.
                            // Keep a slot for the unused binder so all captured
                            // indices retain their meaning. The placeholder is
                            // unreachable, even under dependent binders. A
                            // stuck application still needs the actual IH.
                            let hypothesis = match &result {
                                Value::VLam { body, .. }
                                    if !crate::proof_checker::contains_free_by(
                                        &body.body, 0, &|index| index == 0,
                                    ) =>
                                {
                                    Value::VNeutral(Neutral::NVar(body.env.len()))
                                }
                                _ => apply_induct(argument.clone(), motive.clone(), cases.clone()),
                            };
                            result = apply_value(result, hypothesis);
                        }
                    }
                    return result;
                }
            }
        }
    }
    Value::VNeutral(Neutral::NInduct {
        scrutinee: Arc::new(scrutinee),
        motive: Arc::new(motive),
        cases: cases.into(),
    })
}

/// Path induction on a value.  Reduces `J(_, base, refl) → base`;
/// stays stuck on neutral scrutinees via `NJ`; falls through
/// `NStuck` for non-path, non-neutral heads.
pub fn apply_j(motive: Value, base: Value, scrutinee: Value) -> Value {
    apply_identity_elim(motive, base, scrutinee, false)
}

fn apply_identity_elim(motive: Value, base: Value, scrutinee: Value, dependent: bool) -> Value {
    let path = match scrutinee {
        Value::VRefl(_) => return base,
        Value::VNeutral(n) => n,
        other => Neutral::NStuck(Arc::new(other)),
    };
    let motive = Arc::new(motive);
    let base = Arc::new(base);
    let scrutinee = Arc::new(path);
    Value::VNeutral(if dependent {
        Neutral::NIdElim {
            motive,
            base,
            scrutinee,
        }
    } else {
        Neutral::NJ {
            motive,
            base,
            scrutinee,
        }
    })
}

/// Apply one value to another.
///
/// β-reduces for `VLam`; builds a stuck `NApp` for neutrals; **for
/// non-function heads (soundness gate)** wraps the head in
/// `NStuck` so the resulting `App` is structurally distinct from
/// the bare head.  This closes the disagreement found by
/// `multi_kernel_agreement_on_arbitrary_cert`: pre-the
/// fallback `_ => f` silently dropped the application, making
/// `App(Universe(MAX), x)` evaluate to `Universe(MAX)` and unsoundly
/// matching the term's inferred type.
pub fn apply_value(f: Value, x: Value) -> Value {
    match f {
        Value::VLam { body, .. } => body.apply(x),
        Value::VData {
            name,
            level,
            indices,
            constructors,
            mut arguments,
        } if arguments.len() < indices.len() => {
            arguments.push(x);
            Value::VData {
                name,
                level,
                indices,
                constructors,
                arguments,
            }
        }
        Value::VNeutral(n) => Value::VNeutral(Neutral::NApp(Arc::new(n), Arc::new(x))),
        other => {
            // wrap the non-function head in NStuck so def_eq
            // sees the application structurally and doesn't equate
            // `App(other, x)` with `other`.
            Value::VNeutral(Neutral::NApp(
                Arc::new(Neutral::NStuck(Arc::new(other))),
                Arc::new(x),
            ))
        }
    }
}

/// First projection on a value.  Reduces `VPair(a, _)` → `a`;
/// stays stuck on neutrals via `NFst`; falls through `NStuck` for
/// non-pair, non-neutral heads.
pub fn apply_fst(p: Value) -> Value {
    match p {
        Value::VPair(a, _) => *a,
        Value::VNeutral(n) => Value::VNeutral(Neutral::NFst(Arc::new(n))),
        other => Value::VNeutral(Neutral::NFst(Arc::new(Neutral::NStuck(Arc::new(other))))),
    }
}

/// Second projection on a value.  Symmetric to [`apply_fst`].
pub fn apply_snd(p: Value) -> Value {
    match p {
        Value::VPair(_, b) => *b,
        Value::VNeutral(n) => Value::VNeutral(Neutral::NSnd(Arc::new(n))),
        other => Value::VNeutral(Neutral::NSnd(Arc::new(Neutral::NStuck(Arc::new(other))))),
    }
}

// =============================================================================
// Quote — Value → Term (readback)
// =============================================================================

/// Read back a value into a normal-form Term.  The `level` parameter
/// is the current binding depth; quote uses it to generate fresh
/// de Bruijn indices for Lam bodies.
pub fn quote(value: &Value, level: usize) -> Term {
    match value {
        Value::VData {
            name,
            level: data_level,
            indices,
            constructors,
            arguments,
        } => {
            let index_vars = fresh_values(level, indices.len());
            let data = Term::Data {
                name: name.clone(),
                level: data_level.clone(),
                indices: indices
                    .iter()
                    .enumerate()
                    .map(|(i, c)| quote(&c.apply_fields(&index_vars[..i]), level + i))
                    .collect(),
                constructors: constructors
                    .iter()
                    .map(|constructor| {
                        let previous = fresh_values(level, constructor.fields.len());
                        DataConstructor {
                            fields: constructor
                                .fields
                                .iter()
                                .enumerate()
                                .map(|(i, field)| match field {
                                    FieldValue::Value(c) => DataField::Value(Box::new(quote(
                                        &c.apply_fields(&[]),
                                        level,
                                    ))),
                                    FieldValue::Dependent(c) => DataField::Dependent(Box::new(
                                        quote(&c.apply_fields(&previous[..i]), level + i),
                                    )),
                                    FieldValue::Recursive => DataField::Recursive,
                                    FieldValue::RecursiveAt(indices) => DataField::RecursiveAt(
                                        indices
                                            .iter()
                                            .map(|c| {
                                                quote(&c.apply_fields(&previous[..i]), level + i)
                                            })
                                            .collect(),
                                    ),
                                })
                                .collect(),
                            indices: constructor
                                .indices
                                .iter()
                                .map(|c| quote(&c.apply_fields(&previous), level + previous.len()))
                                .collect(),
                        }
                    })
                    .collect(),
            };
            arguments
                .iter()
                .fold(data, |head, arg| Term::app(head, quote(arg, level)))
        }
        Value::VConstruct {
            data,
            constructor,
            args,
        } => Term::Construct {
            data: Box::new(quote(data, level)),
            constructor: *constructor,
            args: args.iter().map(|t| quote(t, level)).collect(),
        },

        Value::VUniverse(level) => Term::Universe(level.clone()),

        Value::VPi { domain, codomain } => {
            let dom_term = quote(domain, level);
            // Open the closure with a fresh neutral var at the
            // current level, then quote the result at level+1.
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let body_val = codomain.apply(fresh);
            let body_term = quote(&body_val, level + 1);
            Term::Pi(Box::new(dom_term), Box::new(body_term))
        }

        Value::VLam { domain, body } => {
            let dom_term = quote(domain, level);
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let body_val = body.apply(fresh);
            let body_term = quote(&body_val, level + 1);
            Term::Lam(Box::new(dom_term), Box::new(body_term))
        }

        Value::VNeutral(n) => quote_neutral(n, level),

        Value::VSigma { domain, codomain } => {
            let dom_term = quote(domain, level);
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let body_val = codomain.apply(fresh);
            let body_term = quote(&body_val, level + 1);
            Term::Sigma(Box::new(dom_term), Box::new(body_term))
        }

        Value::VPair(a, b) => Term::Pair(Box::new(quote(a, level)), Box::new(quote(b, level))),
        Value::VId { ty, lhs, rhs } => Term::Id {
            ty: Box::new(quote(ty, level)),
            lhs: Box::new(quote(lhs, level)),
            rhs: Box::new(quote(rhs, level)),
        },
        Value::VRefl(value) => Term::Refl(Box::new(quote(value, level))),
    }
}

/// Read back a neutral.  Levels translate into INDICES at readback
/// time: a neutral at level `k` becomes `Var(level - 1 - k)` at the
/// current binding depth.
fn quote_neutral(neutral: &Neutral, level: usize) -> Term {
    match neutral {
        Neutral::NFunExt {
            function_type,
            lhs,
            rhs,
            pointwise,
        } => Term::FunExt {
            function_type: Box::new(quote(function_type, level)),
            lhs: Box::new(quote(lhs, level)),
            rhs: Box::new(quote(rhs, level)),
            pointwise: Box::new(quote(pointwise, level)),
        },
        Neutral::NInduct {
            scrutinee,
            motive,
            cases,
        } => Term::Induct {
            scrutinee: Box::new(quote(scrutinee, level)),
            motive: Box::new(quote(motive, level)),
            cases: cases.iter().map(|t| quote(t, level)).collect(),
        },

        Neutral::NVar(k) => Term::Var(binding_slot(level, *k).unwrap_or(*k)),
        Neutral::NApp(n, x) => {
            let f_term = quote_neutral(n, level);
            let x_term = quote(x, level);
            Term::App(Box::new(f_term), Box::new(x_term))
        }
        Neutral::NFst(n) => Term::Fst(Box::new(quote_neutral(n, level))),
        Neutral::NSnd(n) => Term::Snd(Box::new(quote_neutral(n, level))),
        Neutral::NJ {
            motive,
            base,
            scrutinee,
        } => Term::J {
            motive: Box::new(quote(motive, level)),
            base: Box::new(quote(base, level)),
            scrutinee: Box::new(quote_neutral(scrutinee, level)),
        },
        Neutral::NIdElim {
            motive,
            base,
            scrutinee,
        } => Term::IdElim {
            motive: Box::new(quote(motive, level)),
            base: Box::new(quote(base, level)),
            scrutinee: Box::new(quote_neutral(scrutinee, level)),
        },
        // Read back the wrapped value directly — quote sees exactly
        // what the offending term was, so structural distinctness
        // across `App(Stuck, x)` vs `bare_value` is preserved at
        // readback time.
        Neutral::NStuck(v) => quote(v, level),
    }
}

// =============================================================================
// Definitional equality via NbE
// =============================================================================

/// Definitional equality: two values are equal iff they normalise
/// to the same term.  NbE collapses α/β/η equivalence into pure
/// syntactic comparison after normalisation.
pub fn def_eq(a: &Value, b: &Value, level: usize) -> bool {
    match (a, b) {
        (
            Value::VData {
                name: an,
                level: al,
                indices: ai,
                constructors: ac,
                arguments: aa,
            },
            Value::VData {
                name: bn,
                level: bl,
                indices: bi,
                constructors: bc,
                arguments: ba,
            },
        ) => {
            let index_vars = fresh_values(level, ai.len());
            an == bn
                && crate::proof_checker::level_eq(al, bl)
                && values_def_eq(aa, ba, level)
                && ai.len() == bi.len()
                && ai.iter().zip(bi).enumerate().all(|(i, (a, b))| {
                    def_eq(
                        &a.apply_fields(&index_vars[..i]),
                        &b.apply_fields(&index_vars[..i]),
                        level + i,
                    )
                })
                && ac.len() == bc.len()
                && ac.iter().zip(bc).all(|(a, b)| {
                    let previous = fresh_values(level, a.fields.len());
                    a.fields.len() == b.fields.len()
                        && a.indices.len() == b.indices.len()
                        && a.indices.iter().zip(&b.indices).all(|(a, b)| {
                            def_eq(
                                &a.apply_fields(&previous),
                                &b.apply_fields(&previous),
                                level + previous.len(),
                            )
                        })
                        && a.fields
                            .iter()
                            .zip(&b.fields)
                            .enumerate()
                            .all(|(i, (a, b))| {
                                match (
                                    a.recursive_indices(&previous[..i]),
                                    b.recursive_indices(&previous[..i]),
                                ) {
                                    (Some(a), Some(b)) => values_def_eq(&a, &b, level + i),
                                    (None, None) => {
                                        match (a.domain(&previous[..i]), b.domain(&previous[..i])) {
                                            (Some(a), Some(b)) => def_eq(&a, &b, level + i),
                                            _ => false,
                                        }
                                    }
                                    _ => false,
                                }
                            })
                })
        }
        (
            Value::VConstruct {
                data: ad,
                constructor: ai,
                args: aa,
            },
            Value::VConstruct {
                data: bd,
                constructor: bi,
                args: ba,
            },
        ) => {
            ai == bi
                && def_eq(ad, bd, level)
                && aa.len() == ba.len()
                && aa.iter().zip(ba).all(|(a, b)| def_eq(a, b, level))
        }

        (Value::VUniverse(n), Value::VUniverse(m)) => crate::proof_checker::level_eq(n, m),

        (
            Value::VPi {
                domain: d1,
                codomain: c1,
            },
            Value::VPi {
                domain: d2,
                codomain: c2,
            },
        ) => {
            if !def_eq(d1, d2, level) {
                return false;
            }
            if c1.same_capture(c2) {
                return true;
            }
            // Open both codomains with the same fresh level.
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let b1 = c1.apply(fresh.clone());
            let b2 = c2.apply(fresh);
            def_eq(&b1, &b2, level + 1)
        }

        (
            Value::VLam {
                domain: d1,
                body: b1,
            },
            Value::VLam {
                domain: d2,
                body: b2,
            },
        ) => {
            if !def_eq(d1, d2, level) {
                return false;
            }
            if b1.same_capture(b2) {
                return true;
            }
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let body1 = b1.apply(fresh.clone());
            let body2 = b2.apply(fresh);
            def_eq(&body1, &body2, level + 1)
        }

        // η-equivalence: λx. (f x) ≡ f when x ∉ FV(f).
        // NbE handles this naturally: Lam vs Neutral compares by
        // applying the lam's body to a fresh var and checking
        // equality with `neutral applied to same var`.
        (Value::VLam { body, .. }, other) => eta_match(body, other, level),
        (other, Value::VLam { body, .. }) => eta_match(body, other, level),

        (Value::VNeutral(n1), Value::VNeutral(n2)) => def_eq_neutral(n1, n2, level),

        (
            Value::VSigma {
                domain: d1,
                codomain: c1,
            },
            Value::VSigma {
                domain: d2,
                codomain: c2,
            },
        ) => {
            if !def_eq(d1, d2, level) {
                return false;
            }
            if c1.same_capture(c2) {
                return true;
            }
            let fresh = Value::VNeutral(Neutral::NVar(level));
            let b1 = c1.apply(fresh.clone());
            let b2 = c2.apply(fresh);
            def_eq(&b1, &b2, level + 1)
        }

        (Value::VPair(a1, b1), Value::VPair(a2, b2)) => {
            def_eq(a1, a2, level) && def_eq(b1, b2, level)
        }

        (Value::VPair(first, second), other) | (other, Value::VPair(first, second)) => {
            def_eq(first, &apply_fst(other.clone()), level)
                && def_eq(second, &apply_snd(other.clone()), level)
        }

        (
            Value::VId {
                ty: t1,
                lhs: l1,
                rhs: r1,
            },
            Value::VId {
                ty: t2,
                lhs: l2,
                rhs: r2,
            },
        ) => def_eq(t1, t2, level) && def_eq(l1, l2, level) && def_eq(r1, r2, level),

        (Value::VRefl(v1), Value::VRefl(v2)) => def_eq(v1, v2, level),

        _ => false,
    }
}

/// η-match helper: open the lam's body with a fresh variable and
/// compare to `other applied to that fresh variable`.
fn eta_match(body: &Closure, other: &Value, level: usize) -> bool {
    let fresh = Value::VNeutral(Neutral::NVar(level));
    let body_val = body.apply(fresh.clone());
    let other_app = apply_value(other.clone(), fresh);
    def_eq(&body_val, &other_app, level + 1)
}

// A stuck computation can be a DAG even when its syntax was a short sequence
// of local definitions. Compare each pair of neutral nodes once. All operands
// stay borrowed from the two roots, at the same level, for this entire walk.
// Pointer pairs only deduplicate work. Each distinct pair must still pass the
// corresponding conversion rule. At most |left nodes| × |right nodes| pairs
// can enter the work list. Opening a closure starts a separate walk.
fn def_eq_neutral<'a>(a: &'a Neutral, b: &'a Neutral, level: usize) -> bool {
    use Neutral::*;
    use std::ptr::from_ref;
    if let (NVar(i), NVar(j)) = (a, b) {
        return i == j;
    }
    let mut pending = vec![(a, b)];
    let mut seen = std::collections::BTreeSet::from([(from_ref(a), from_ref(b))]);
    while let Some((left, right)) = pending.pop() {
        let mut enqueue = |x: &'a Neutral, y: &'a Neutral| {
            if seen.insert((from_ref(x), from_ref(y))) {
                pending.push((x, y));
            }
        };
        let mut compare = |x: &'a Value, y: &'a Value| match (x, y) {
            (Value::VNeutral(l), Value::VNeutral(r)) => {
                enqueue(l, r);
                true
            }
            _ => def_eq(x, y, level),
        };
        let equal = match (left, right) {
            (NVar(i), NVar(j)) => i == j,
            (
                NInduct {
                    scrutinee: a,
                    motive: am,
                    cases: ac,
                },
                NInduct {
                    scrutinee: b,
                    motive: bm,
                    cases: bc,
                },
            ) => {
                ac.len() == bc.len()
                    && compare(a, b)
                    && compare(am, bm)
                    && ac.iter().zip(bc.iter()).all(|(x, y)| compare(x, y))
            }
            (NApp(f1, x1), NApp(f2, x2)) => {
                let same = compare(x1, x2);
                enqueue(f1, f2);
                same
            }
            (NFst(n1), NFst(n2)) | (NSnd(n1), NSnd(n2)) => {
                enqueue(n1, n2);
                true
            }
            (
                NJ {
                    motive: m1,
                    base: b1,
                    scrutinee: s1,
                },
                NJ {
                    motive: m2,
                    base: b2,
                    scrutinee: s2,
                },
            )
            | (
                NIdElim {
                    motive: m1,
                    base: b1,
                    scrutinee: s1,
                },
                NIdElim {
                    motive: m2,
                    base: b2,
                    scrutinee: s2,
                },
            ) => {
                let same = compare(m1, m2) && compare(b1, b2);
                enqueue(s1, s2);
                same
            }
            (
                NFunExt {
                    function_type: a,
                    lhs: b,
                    rhs: c,
                    pointwise: d,
                },
                NFunExt {
                    function_type: e,
                    lhs: f,
                    rhs: g,
                    pointwise: h,
                },
            ) => compare(a, e) && compare(b, f) && compare(c, g) && compare(d, h),
            (NStuck(x), NStuck(y)) => compare(x, y),
            _ => false,
        };
        if !equal {
            return false;
        }
    }
    true
}

// =============================================================================
// Type-checker (NbE-based)
// =============================================================================

/// NbE type-check context: a stack of (value, type) pairs at each
/// binder. value is a fresh neutral at the binder's level; type is
/// the binder's domain (as a value).
#[derive(Debug, Clone, Default)]
pub struct NbeContext {
    foundation: Foundation,
    /// Checked bindings, outermost-first. Definitions retain their source so
    /// expected families can reach introductions without reducing arbitrary
    /// applications or discarding their type annotations.
    bindings: Vec<Binding>,
    /// Stack of binder values (used as the env for eval).
    /// Assumptions are fresh neutrals; definitions are checked values.
    env: Env,
}

#[derive(Debug, Clone)]
struct Binding {
    ty: Arc<Value>,
    definition: Option<Arc<Term>>,
}

impl NbeContext {
    /// Construct an empty context.
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct an empty context under an explicit logical foundation.
    pub fn with_foundation(foundation: Foundation) -> Self {
        Self {
            foundation,
            ..Self::default()
        }
    }

    /// Current binding depth (level for next fresh neutral).
    pub fn level(&self) -> usize {
        self.env.len()
    }

    /// Extend the context with a new binder of the given domain
    /// type.  The new binder's value is a fresh neutral at the
    /// current level.
    pub fn extend(&self, domain_value: Value) -> Self {
        let mut bindings = self.bindings.clone();
        bindings.push(Binding {
            ty: Arc::new(domain_value),
            definition: None,
        });
        let mut new_env = self.env.clone();
        new_env.push(Arc::new(Value::VNeutral(Neutral::NVar(self.env.len()))));
        Self {
            bindings,
            env: new_env,
            foundation: self.foundation,
        }
    }

    /// Extend with a checked transparent definition rather than a neutral.
    fn define(&self, ty: Value, value: Value, source: &Term) -> Self {
        let mut extended = self.clone();
        extended.bindings.push(Binding {
            ty: Arc::new(ty),
            definition: Some(Arc::new(source.clone())),
        });
        extended.env.push(Arc::new(value));
        extended
    }

    /// Look up the type of variable at de Bruijn index `i`.
    pub fn lookup(&self, i: usize) -> Option<&Value> {
        let binding = crate::binders::lookup_binding(&self.bindings, i)?;
        Some(binding.ty.as_ref())
    }

    /// Unfold only a checked local definition. Its source predates its own
    /// binder and every subsequent binder, so weaken across exactly i + 1.
    fn definition(&self, i: usize) -> Option<Term> {
        let position = binding_slot(self.bindings.len(), i)?;
        let source = self.bindings[position].definition.as_ref()?;
        Some(crate::proof_checker::shift_up((**source).clone(), i + 1, 0))
    }

    /// The current evaluation environment.
    pub fn env(&self) -> &Env {
        &self.env
    }
}

/// Infer the type of `term` under `ctx`. NbE-based — uses semantic
/// values internally, returns the inferred type as a Term (quoted).
/// T-Universe retains each nonliteral level expression inside its exact successor.
///
/// **Architectural twin** of `proof_checker::infer`: same input/
/// output behavior, different evaluation strategy.
pub fn infer(ctx: &NbeContext, term: &Term) -> Result<Term, CheckError> {
    let work = WorkStack::default();
    let inferred_value = work.run(infer_rule(
        work.clone(),
        Rc::new(ctx.clone()),
        Cow::Borrowed(term),
    ))?;
    Ok(quote(&inferred_value, ctx.level()))
}

fn fresh_values(level: usize, count: usize) -> Vec<Value> {
    (0..count)
        .map(|i| Value::VNeutral(Neutral::NVar(level + i)))
        .collect()
}

fn apply_values(head: Value, arguments: Vec<Value>) -> Value {
    arguments.into_iter().fold(head, apply_value)
}

fn values_def_eq(a: &[Value], b: &[Value], level: usize) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| def_eq(a, b, level))
}

async fn check_index_arguments<'a, 'source>(
    work: &WorkStack<'a>,
    ctx: &Rc<NbeContext>,
    telescope: &[Closure],
    arguments: &'source [Term],
    child: Children<'a, 'source>,
) -> Result<Vec<Value>, CheckError> {
    if telescope.len() != arguments.len() {
        return Err(CheckError::InvalidInductive(
            "family index arity mismatch".into(),
        ));
    }
    let mut values = Vec::new();
    for (domain, argument) in telescope.iter().zip(arguments) {
        request_check(
            &work,
            ctx.clone(),
            child(argument),
            &domain.apply_fields(&values),
        )
        .await?;
        values.push(eval(argument, ctx.env()));
    }
    Ok(values)
}

/// Internal: infer the type as a semantic Value (avoids quote/eval
/// roundtrips during recursive checking).
fn request_infer<'a>(
    work: &WorkStack<'a>,
    ctx: Rc<NbeContext>,
    term: Input<'a>,
) -> impl Future<Output = Result<Value, CheckError>> + 'a + use<'a> {
    work.premise(infer_rule(work.clone(), ctx, term))
}

fn request_check<'a>(
    work: &WorkStack<'a>,
    ctx: Rc<NbeContext>,
    term: Input<'a>,
    expected: &Value,
) -> impl Future<Output = Result<(), CheckError>> + 'a + use<'a> {
    work.premise(check_rule(work.clone(), ctx, term, expected.clone()))
}

async fn infer_rule<'a>(
    work: WorkStack<'a>,
    ctx: Rc<NbeContext>,
    term: Input<'a>,
) -> Result<Value, CheckError> {
    match term {
        Cow::Borrowed(term) => infer_term(work, &ctx, term, |child| Cow::Borrowed(child)).await,
        Cow::Owned(term) => infer_term(work, &ctx, &term, copy_child).await,
    }
}

async fn infer_term<'a, 'source>(
    work: WorkStack<'a>,
    ctx: &Rc<NbeContext>,
    term: &'source Term,
    child: Children<'a, 'source>,
) -> Result<Value, CheckError> {
    match term {
        Term::FunExt {
            function_type,
            lhs,
            rhs,
            pointwise,
        } => {
            if ctx.foundation != Foundation::FunctionExtensionality {
                return Err(CheckError::FoundationRequired(
                    Foundation::FunctionExtensionality,
                ));
            }
            let kind = request_infer(&work, ctx.clone(), child(function_type)).await?;
            expect_universe(&kind)
                .ok_or_else(|| CheckError::NotAType((**function_type).clone()))?;
            let function = eval(function_type, ctx.env());
            let Value::VPi { domain, codomain } = &function else {
                return Err(CheckError::NotAFunction(quote(&function, ctx.level())));
            };
            request_check(&work, ctx.clone(), child(lhs), &function).await?;
            request_check(&work, ctx.clone(), child(rhs), &function).await?;
            let left = eval(lhs, ctx.env());
            let right = eval(rhs, ctx.env());
            // Build the dependent premise in the semantic domain, independently
            // of the substitution checker's syntactic shifting algorithm.
            let probe = Value::VNeutral(Neutral::NVar(ctx.level()));
            let pointwise_body = Value::VId {
                ty: Box::new(codomain.apply(probe.clone())),
                lhs: Box::new(apply_value(left.clone(), probe.clone())),
                rhs: Box::new(apply_value(right.clone(), probe)),
            };
            let premise = Term::pi(
                quote(domain, ctx.level()),
                quote(&pointwise_body, ctx.level() + 1),
            );
            request_check(
                &work,
                ctx.clone(),
                child(pointwise),
                &eval(&premise, ctx.env()),
            )
            .await?;
            Ok(Value::VId {
                ty: Box::new(function),
                lhs: Box::new(left),
                rhs: Box::new(right),
            })
        }

        Term::Let { value, body } => {
            let ty = request_infer(&work, ctx.clone(), child(value)).await?;
            request_infer(
                &work,
                Rc::new(ctx.define(ty, eval(value, ctx.env()), value)),
                child(body),
            )
            .await
        }

        Term::Data {
            level,
            indices,
            constructors,
            ..
        } => {
            let mut index_context = Rc::clone(ctx);
            for ty in indices {
                let kind = request_infer(&work, index_context.clone(), child(ty)).await?;
                expect_universe(&kind).ok_or_else(|| CheckError::NotAType(ty.clone()))?;
                index_context = Rc::new(index_context.extend(eval(ty, index_context.env())));
            }
            let declaration = eval(term, ctx.env());
            let Value::VData {
                indices: index_domains,
                ..
            } = &declaration
            else {
                unreachable!()
            };
            for constructor in constructors {
                let mut local = Rc::clone(ctx);
                for field in &constructor.fields {
                    let domain = match field {
                        DataField::Value(ty) | DataField::Dependent(ty) => {
                            let field_ctx = if matches!(field, DataField::Dependent(_)) {
                                &local
                            } else {
                                ctx
                            };
                            let kind = request_infer(&work, field_ctx.clone(), child(ty)).await?;
                            let field_level = expect_universe(&kind)
                                .ok_or_else(|| CheckError::NotAType((**ty).clone()))?;
                            if !crate::proof_checker::level_eq(
                                &field_level.max_with(level.clone()),
                                level,
                            ) {
                                return Err(CheckError::InvalidInductive(
                                    "field exceeds declaration universe".into(),
                                ));
                            }
                            eval(ty, field_ctx.env())
                        }
                        DataField::Recursive => apply_values(
                            declaration.clone(),
                            check_index_arguments(&work, &local, index_domains, &[], child).await?,
                        ),
                        DataField::RecursiveAt(arguments) => apply_values(
                            declaration.clone(),
                            check_index_arguments(&work, &local, index_domains, arguments, child)
                                .await?,
                        ),
                    };
                    local = Rc::new(local.extend(domain));
                }
                check_index_arguments(&work, &local, index_domains, &constructor.indices, child)
                    .await?;
            }
            let signature = indices
                .iter()
                .rev()
                .fold(Term::Universe(level.clone().normalize()), |result, ty| {
                    Term::pi(ty.clone(), result)
                });
            Ok(eval(&signature, ctx.env()))
        }
        Term::Construct {
            data,
            constructor,
            args,
        } => {
            request_infer(&work, ctx.clone(), child(data)).await?;
            let declaration = eval(data, ctx.env());
            let Value::VData {
                constructors,
                arguments,
                ..
            } = &declaration
            else {
                return Err(CheckError::InvalidInductive(
                    "constructor owner is not a data declaration".into(),
                ));
            };
            if !arguments.is_empty() {
                return Err(CheckError::InvalidInductive(
                    "constructor owner is an applied family".into(),
                ));
            }
            let constructor = constructors
                .get(*constructor)
                .ok_or_else(|| CheckError::InvalidInductive("unknown constructor".into()))?;
            if constructor.fields.len() != args.len() {
                return Err(CheckError::InvalidInductive(
                    "constructor field arity mismatch".into(),
                ));
            }
            let mut previous = Vec::with_capacity(args.len());
            for (field, argument) in constructor.fields.iter().zip(args) {
                let expected = field.domain(&previous).unwrap_or_else(|| {
                    apply_values(
                        declaration.clone(),
                        field.recursive_indices(&previous).unwrap(),
                    )
                });
                request_check(&work, ctx.clone(), child(argument), &expected).await?;
                previous.push(eval(argument, ctx.env()));
            }
            let result = constructor
                .indices
                .iter()
                .map(|c| c.apply_fields(&previous))
                .collect();
            Ok(apply_values(declaration, result))
        }
        Term::Induct {
            scrutinee,
            motive,
            cases,
        } => {
            let mut declaration = request_infer(&work, ctx.clone(), child(scrutinee)).await?;
            let values = match &mut declaration {
                Value::VData {
                    indices, arguments, ..
                } if indices.len() == arguments.len() => std::mem::take(arguments),
                _ => {
                    return Err(CheckError::InvalidInductive(
                        "induction requires a fully applied data family".into(),
                    ));
                }
            };
            let raw_declaration = quote(&declaration, ctx.level());
            let Term::Data { constructors, .. } = &raw_declaration else {
                unreachable!()
            };
            request_infer(&work, ctx.clone(), copy_child(&raw_declaration)).await?;
            let Value::VData { indices, .. } = &declaration else {
                unreachable!()
            };
            let mut motive_kind = request_infer(&work, ctx.clone(), child(motive)).await?;
            let mut references = Vec::new();
            for index_domain in indices {
                let Value::VPi { domain, codomain } = motive_kind else {
                    return Err(CheckError::InvalidInductive(
                        "induction motive omits a family index".into(),
                    ));
                };
                if !def_eq(
                    &domain,
                    &index_domain.apply_fields(&references),
                    ctx.level() + references.len(),
                ) {
                    return Err(CheckError::InvalidInductive(
                        "induction motive index domain mismatch".into(),
                    ));
                }
                let reference = Value::VNeutral(Neutral::NVar(ctx.level() + references.len()));
                motive_kind = codomain.apply(reference.clone());
                references.push(reference);
            }
            let Value::VPi { domain, codomain } = motive_kind else {
                return Err(CheckError::InvalidInductive(
                    "induction motive is not a family".into(),
                ));
            };
            let depth = ctx.level() + references.len();
            if !def_eq(
                &domain,
                &apply_values(declaration.clone(), references),
                depth,
            ) || expect_universe(&codomain.apply(Value::VNeutral(Neutral::NVar(depth))))
                .is_none()
            {
                return Err(CheckError::InvalidInductive(
                    "induction motive domain or universe mismatch".into(),
                ));
            }
            if cases.len() != constructors.len() {
                return Err(CheckError::InvalidInductive(
                    "induction case count mismatch".into(),
                ));
            }
            for (index, (constructor, case)) in constructors.iter().zip(cases).enumerate() {
                let expected = crate::proof_checker::induction_case_type(
                    &raw_declaration,
                    motive,
                    index,
                    constructor,
                );
                request_check(&work, ctx.clone(), child(case), &eval(&expected, ctx.env())).await?;
            }
            Ok(apply_value(
                apply_values(eval(motive, ctx.env()), values),
                eval(scrutinee, ctx.env()),
            ))
        }

        Term::Var(i) => ctx
            .lookup(*i)
            .cloned()
            .ok_or(CheckError::UnboundVariable(*i)),

        // The same exact level algebra; the wire width does not cap universes.
        Term::Universe(level) => Ok(Value::VUniverse(crate::proof_checker::universe_successor(
            level.clone(),
        ))),

        Term::Pi(a, b) => {
            let a_ty = request_infer(&work, ctx.clone(), child(a)).await?;
            let n = expect_universe(&a_ty).ok_or_else(|| CheckError::NotAType((**a).clone()))?;
            let a_value = eval(a, ctx.env());
            let extended = Rc::new(ctx.extend(a_value));
            let b_ty = request_infer(&work, extended.clone(), child(b)).await?;
            let m = expect_universe(&b_ty).ok_or_else(|| CheckError::NotAType((**b).clone()))?;
            Ok(Value::VUniverse(n.max_with(m)))
        }

        Term::Lam(..) => {
            // Infer a lambda telescope in its progressively extended context,
            // then read back the final codomain once. Quoting at every binder
            // repeatedly normalizes the whole remaining dependent signature.
            let mut domains = Vec::new();
            let mut extended = Rc::clone(ctx);
            let mut body = term;
            while let Term::Lam(domain, inner) = body {
                let kind = request_infer(&work, extended.clone(), child(domain)).await?;
                expect_universe(&kind).ok_or_else(|| CheckError::NotAType((**domain).clone()))?;
                let value = eval(domain, extended.env());
                extended = Rc::new(extended.extend(value));
                domains.push(domain);
                body = inner;
            }
            let body_type = request_infer(&work, extended.clone(), child(body)).await?;
            let result = domains
                .into_iter()
                .rev()
                .fold(quote(&body_type, extended.level()), |codomain, domain| {
                    Term::Pi(domain.clone(), Box::new(codomain))
                });
            Ok(eval(&result, ctx.env()))
        }

        Term::App(f, x) => {
            let f_ty = request_infer(&work, ctx.clone(), child(f)).await?;
            let (dom, codom) = match f_ty {
                Value::VPi { domain, codomain } => (domain, codomain),
                other => {
                    return Err(CheckError::NotAFunction(quote(&other, ctx.level())));
                }
            };
            request_check(&work, ctx.clone(), child(x), &dom)
                .await
                .map_err(CheckError::in_domain)?;
            let x_value = eval(x, ctx.env());
            Ok(codom.apply(x_value))
        }

        // T-Sigma-Form (NbE): Σ(x:A).B : Universe(max(level(A), level(B)))
        Term::Sigma(a, b) => {
            let a_ty = request_infer(&work, ctx.clone(), child(a)).await?;
            let n = expect_universe(&a_ty).ok_or_else(|| CheckError::NotAType((**a).clone()))?;
            let a_value = eval(a, ctx.env());
            let extended = Rc::new(ctx.extend(a_value));
            let b_ty = request_infer(&work, extended.clone(), child(b)).await?;
            let m = expect_universe(&b_ty).ok_or_else(|| CheckError::NotAType((**b).clone()))?;
            Ok(Value::VUniverse(n.max_with(m)))
        }

        // T-Pair-Intro (NbE): synthesis-mode mirror.  The synthesised
        // Σ is non-dependent (`B` doesn't reference de Bruijn 0);
        // dependent claims are reached via `check`.  The closure
        // body is the quoted snd-type at the OUTER level; we
        // produce it via `Term::Pair`'s ad-hoc shift through
        // re-evaluation below.
        Term::Pair(a, b) => {
            let a_ty = request_infer(&work, ctx.clone(), child(a)).await?;
            let b_ty = request_infer(&work, ctx.clone(), child(b)).await?;
            let b_ty_term = quote(&b_ty, ctx.level());
            // Build a Σ-value using the existing Lam/Pi closure
            // infrastructure: we evaluate `Sigma(quote(a_ty),
            // shift_up(b_ty_term))` so the closure captures the
            // current env at the binding site (the trick used by
            // T-Lam-Intro above for Pi-from-Lam).
            let a_ty_term = quote(&a_ty, ctx.level());
            let b_ty_shifted = crate::proof_checker::lift_term_one_binder(b_ty_term);
            let result = Term::Sigma(Box::new(a_ty_term), Box::new(b_ty_shifted));
            Ok(eval(&result, ctx.env()))
        }

        // T-Fst-Elim (NbE): Fst(p) : A where p : Σ(A, B).
        Term::Fst(p) => {
            let p_ty = request_infer(&work, ctx.clone(), child(p)).await?;
            match p_ty {
                Value::VSigma { domain, .. } => Ok(*domain),
                other => Err(CheckError::NotASigma(quote(&other, ctx.level()))),
            }
        }

        // T-Snd-Elim (NbE): Snd(p) : B[Fst(p)/0] where p : Σ(A, B).
        // Discharge the dependency by applying the codomain closure
        // to `Fst(p)`'s VALUE — this is the NbE realisation of the
        // term-level substitution `B[Fst(p)/0]`.
        Term::Snd(p) => {
            let p_ty = request_infer(&work, ctx.clone(), child(p)).await?;
            match p_ty {
                Value::VSigma { codomain, .. } => {
                    let p_value = eval(p, ctx.env());
                    let fst_value = apply_fst(p_value);
                    Ok(codomain.apply(fst_value))
                }
                other => Err(CheckError::NotASigma(quote(&other, ctx.level()))),
            }
        }

        // ---- Identity types ----

        // T-Id-Form: A : Universe(n), a, b : A ⇒ Id(A, a, b) : Universe(n).
        Term::Id { ty, lhs, rhs } => {
            let ty_kind = request_infer(&work, ctx.clone(), child(ty)).await?;
            let n =
                expect_universe(&ty_kind).ok_or_else(|| CheckError::NotAType((**ty).clone()))?;
            let ty_value = eval(ty, ctx.env());
            request_check(&work, ctx.clone(), child(lhs), &ty_value)
                .await
                .map_err(CheckError::in_domain)?;
            request_check(&work, ctx.clone(), child(rhs), &ty_value)
                .await
                .map_err(CheckError::in_domain)?;
            Ok(Value::VUniverse(n))
        }

        // T-Refl-Intro: a : A ⇒ Refl(a) : Id(A, a, a).
        Term::Refl(value) => {
            let value_ty = request_infer(&work, ctx.clone(), child(value)).await?;
            let value_eval = eval(value, ctx.env());
            Ok(Value::VId {
                ty: Box::new(value_ty),
                lhs: Box::new(value_eval.clone()),
                rhs: Box::new(value_eval),
            })
        }

        // Equality elimination, checked in the semantic domain. A dependent
        // motive receives both a fresh endpoint and a fresh proof of its path.
        Term::J {
            motive,
            base,
            scrutinee,
        }
        | Term::IdElim {
            motive,
            base,
            scrutinee,
        } => {
            let dependent = matches!(term, Term::IdElim { .. });
            let s_ty = request_infer(&work, ctx.clone(), child(scrutinee)).await?;
            let (a_ty, a_lhs, a_rhs) = match s_ty {
                Value::VId { ty, lhs, rhs } => (ty, lhs, rhs),
                other => return Err(CheckError::NotAnIdentity(quote(&other, ctx.level()))),
            };

            let motive_ty = request_infer(&work, ctx.clone(), child(motive)).await?;
            let (motive_dom, motive_codom) = match &motive_ty {
                Value::VPi { domain, codomain } => (domain.clone(), codomain.clone()),
                _ => return Err(CheckError::NotAValidJMotive((**motive).clone())),
            };
            if !def_eq(&motive_dom, &a_ty, ctx.level()) {
                return Err(CheckError::DomainMismatch {
                    expected: quote(&a_ty, ctx.level()),
                    actual: quote(&motive_dom, ctx.level()),
                });
            }
            // Validate motive's codomain is a Universe at every input.
            let probe = Value::VNeutral(Neutral::NVar(ctx.level()));
            let codom_at_probe = motive_codom.apply(probe.clone());
            let result_kind = if dependent {
                let Value::VPi { domain, codomain } = codom_at_probe else {
                    return Err(CheckError::NotAValidJMotive((**motive).clone()));
                };
                let expected = Value::VId {
                    ty: a_ty.clone(),
                    lhs: a_lhs.clone(),
                    rhs: Box::new(probe),
                };
                if !def_eq(&domain, &expected, ctx.level() + 1) {
                    return Err(CheckError::DomainMismatch {
                        expected: quote(&expected, ctx.level() + 1),
                        actual: quote(&domain, ctx.level() + 1),
                    });
                }
                codomain.apply(Value::VNeutral(Neutral::NVar(ctx.level() + 1)))
            } else {
                codom_at_probe
            };
            if expect_universe(&result_kind).is_none() {
                return Err(CheckError::NotAValidJMotive((**motive).clone()));
            }

            // The base uses the left endpoint and, for IdElim, reflexivity.
            let motive_value = eval(motive, ctx.env());
            let mut expected_base_ty = apply_value(motive_value.clone(), (*a_lhs).clone());
            if dependent {
                expected_base_ty = apply_value(expected_base_ty, Value::VRefl(a_lhs));
            }
            request_check(&work, ctx.clone(), child(base), &expected_base_ty)
                .await
                .map_err(CheckError::in_domain)?;

            // The result retains the right endpoint and the supplied proof.
            let result = apply_value(motive_value, *a_rhs);
            Ok(if dependent {
                apply_value(result, eval(scrutinee, ctx.env()))
            } else {
                result
            })
        }
    }
}

/// Check that `term` has type `expected` under `ctx`. NbE-based.
///
/// **Architectural twin** of `proof_checker::check`. The two
/// implementations MUST agree on every well-typed certificate;
/// disagreements are bugs in either side.
pub fn check(ctx: &NbeContext, term: &Term, expected: &Term) -> Result<(), CheckError> {
    let work = WorkStack::default();
    let kind = work.run(infer_rule(
        work.clone(),
        Rc::new(ctx.clone()),
        Cow::Borrowed(expected),
    ))?;
    expect_universe(&kind).ok_or_else(|| CheckError::NotAType(expected.clone()))?;
    check_value(ctx, term, &eval(expected, ctx.env()))
}

// Expected types are semantic values. Dependent families are instantiated by
// closure application, independently of the substitution checker's algorithm.
fn check_value(ctx: &NbeContext, term: &Term, expected: &Value) -> Result<(), CheckError> {
    let work = WorkStack::default();
    work.run(check_rule(
        work.clone(),
        Rc::new(ctx.clone()),
        Cow::Borrowed(term),
        expected.clone(),
    ))
}

async fn check_rule<'a>(
    work: WorkStack<'a>,
    ctx: Rc<NbeContext>,
    term: Input<'a>,
    expected: Value,
) -> Result<(), CheckError> {
    match term {
        Cow::Borrowed(term) => {
            check_term(work, &ctx, term, &expected, |child| Cow::Borrowed(child)).await
        }
        Cow::Owned(term) => check_term(work, &ctx, &term, &expected, copy_child).await,
    }
}

async fn check_term<'a, 'source>(
    work: WorkStack<'a>,
    ctx: &Rc<NbeContext>,
    term: &'source Term,
    expected: &Value,
    child: Children<'a, 'source>,
) -> Result<(), CheckError> {
    if let Term::Var(index) = term {
        // A local definition already has a checked type. Reuse that judgment
        // when conversion suffices; unfolding and rechecking every proof use
        // can make a sequence of small lemmas exponentially expensive.
        let actual = ctx
            .lookup(*index)
            .ok_or(CheckError::UnboundVariable(*index))?;
        if def_eq(actual, expected, ctx.level()) {
            return Ok(());
        }
        // Bidirectional introductions may require a more precise expected
        // family than their synthesized type (notably dependent pairs).
        if let Some(source) = ctx.definition(*index) {
            return request_check(&work, ctx.clone(), copy_child(&source), expected).await;
        }
    }
    if let Term::Let { value, body } = term {
        let ty = request_infer(&work, ctx.clone(), child(value)).await?;
        return request_check(
            &work,
            Rc::new(ctx.define(ty, eval(value, ctx.env()), value)),
            child(body),
            expected,
        )
        .await;
    }
    match (term, expected) {
        (
            Term::Lam(domain, body),
            Value::VPi {
                domain: expected_domain,
                codomain,
            },
        ) => {
            let kind = request_infer(&work, ctx.clone(), child(domain)).await?;
            expect_universe(&kind).ok_or_else(|| CheckError::NotAType((**domain).clone()))?;
            let actual_domain = eval(domain, ctx.env());
            if !def_eq(&actual_domain, expected_domain, ctx.level()) {
                return Err(CheckError::TypeMismatch {
                    expected: quote(expected_domain, ctx.level()),
                    actual: (**domain).clone(),
                });
            }
            let fresh = Value::VNeutral(Neutral::NVar(ctx.level()));
            return request_check(
                &work,
                Rc::new(ctx.extend(actual_domain)),
                child(body),
                &codomain.apply(fresh),
            )
            .await;
        }
        (Term::Pair(first, second), Value::VSigma { domain, codomain }) => {
            request_check(&work, ctx.clone(), child(first), domain).await?;
            return request_check(
                &work,
                ctx.clone(),
                child(second),
                &codomain.apply(eval(first, ctx.env())),
            )
            .await;
        }
        (Term::Refl(value), Value::VId { ty, lhs, rhs }) => {
            request_check(&work, ctx.clone(), child(value), ty)
                .await
                .map_err(CheckError::in_domain)?;
            let actual = eval(value, ctx.env());
            if def_eq(&actual, lhs, ctx.level()) && def_eq(&actual, rhs, ctx.level()) {
                return Ok(());
            }
            return Err(CheckError::TypeMismatch {
                expected: quote(expected, ctx.level()),
                actual: quote(
                    &Value::VId {
                        ty: ty.clone(),
                        lhs: Box::new(actual.clone()),
                        rhs: Box::new(actual),
                    },
                    ctx.level(),
                ),
            });
        }
        _ => {}
    }
    let inferred = request_infer(&work, ctx.clone(), child(term)).await?;
    if def_eq(&inferred, expected, ctx.level()) {
        Ok(())
    } else {
        Err(CheckError::TypeMismatch {
            expected: quote(expected, ctx.level()),
            actual: quote(&inferred, ctx.level()),
        })
    }
}

/// If `value` is `VUniverse(level)`, return the normalised level;
/// else `None`.  Universe-polymorphic — the returned level may be
/// symbolic.
fn expect_universe(value: &Value) -> Option<Level> {
    match value {
        Value::VUniverse(level) => Some(level.clone().normalize()),
        _ => None,
    }
}

// =============================================================================
// Certificate verification (parity with proof_checker::Certificate::verify)
// =============================================================================

/// Verify a closed certificate with NbE, including ordinary formation checking
/// of its claimed type at every universe level.
pub fn verify_certificate(cert: &crate::proof_checker::Certificate) -> Result<(), CheckError> {
    verify_certificate_with_foundation(cert, Foundation::Intensional)
}

/// Verify with an explicit foundation; the default entry point stays intensional.
pub fn verify_certificate_with_foundation(
    cert: &crate::proof_checker::Certificate,
    foundation: Foundation,
) -> Result<(), CheckError> {
    let ctx = NbeContext::with_foundation(foundation);
    let claimed_kind = infer(&ctx, &cert.claimed_type)?;
    let claimed_kind_value = eval(&claimed_kind, ctx.env());
    if expect_universe(&claimed_kind_value).is_none() {
        return Err(CheckError::ClaimedTypeNotAType {
            claimed_type: cert.claimed_type.clone(),
            actual: claimed_kind,
        });
    }
    check_value(&ctx, &cert.term, &eval(&cert.claimed_type, ctx.env()))
}

// =============================================================================
// Tests — parity + agreement pins
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    use crate::proof_checker::Certificate;

    /// Build the polymorphic-identity certificate (same as
    /// proof_checker::tests). Term: λ(A:Universe(0)). λ(x:Var(0)). Var(0).
    /// Type: Π(A:Universe(0)). Π(x:Var(0)). Var(1).
    fn polymorphic_identity() -> Certificate {
        let term = Term::lam(Term::universe(0), Term::lam(Term::var(0), Term::var(0)));
        let claimed_type = Term::pi(Term::universe(0), Term::pi(Term::var(0), Term::var(1)));
        Certificate {
            term,
            claimed_type,
            metadata: std::collections::BTreeMap::new(),
        }
    }

    /// Build the simpler identity at Universe(0): λ(x:Universe(0)). x.
    /// Type: Π(x:Universe(0)). Universe(0).
    fn identity_universe_0() -> Certificate {
        let term = Term::lam(Term::universe(0), Term::var(0));
        let claimed_type = Term::pi(Term::universe(0), Term::universe(0));
        Certificate {
            term,
            claimed_type,
            metadata: std::collections::BTreeMap::new(),
        }
    }

    // ----- Eval / Quote roundtrip -----

    #[test]
    fn eval_quote_universe_round_trip() {
        let env: Env = vec![];
        let v = eval(&Term::universe(0), &env);
        assert!(matches!(&v, Value::VUniverse(l) if l.as_concrete() == Some(0)));
        let t = quote(&v, 0);
        assert!(matches!(&t, Term::Universe(l) if l.as_concrete() == Some(0)));
    }

    #[test]
    fn eval_quote_lam_round_trip_preserves_alpha() {
        // λ(x : U_0). x — should round-trip identically.
        let term = Term::lam(Term::universe(0), Term::var(0));
        let v = eval(&term, &vec![]);
        let t = quote(&v, 0);
        // After eval/quote, the Lam structure is preserved.
        assert!(matches!(t, Term::Lam(..)));
    }

    // ----- def_eq agreement with proof_checker -----

    #[test]
    fn def_eq_alpha_equivalence() {
        // λ(x : U_0). x  vs  λ(y : U_0). y — same after de Bruijn.
        let a = Term::lam(Term::universe(0), Term::var(0));
        let b = Term::lam(Term::universe(0), Term::var(0));
        let v_a = eval(&a, &vec![]);
        let v_b = eval(&b, &vec![]);
        assert!(def_eq(&v_a, &v_b, 0));
    }

    #[test]
    fn def_eq_distinct_universes_rejected() {
        let v_a = Value::VUniverse(Level::Concrete(0));
        let v_b = Value::VUniverse(Level::Concrete(1));
        assert!(!def_eq(&v_a, &v_b, 0));
    }

    // ----- Certificate verification: NbE accepts known-good -----

    #[test]
    fn nbe_accepts_polymorphic_identity_certificate() {
        let cert = polymorphic_identity();
        let result = verify_certificate(&cert);
        assert!(
            result.is_ok(),
            "NbE must accept the polymorphic identity: {:?}",
            result,
        );
    }

    #[test]
    fn nbe_accepts_identity_universe_0_certificate() {
        let cert = identity_universe_0();
        let result = verify_certificate(&cert);
        assert!(
            result.is_ok(),
            "NbE must accept identity_universe_0: {:?}",
            result,
        );
    }

    // ----- Differential agreement (the load-bearing pin) -----

    #[test]
    fn nbe_and_proof_checker_agree_on_polymorphic_identity() {
        let cert = polymorphic_identity();
        let nbe_outcome = verify_certificate(&cert);
        let trusted_outcome = cert.verify();
        // Both kernels must agree on the polymorphic identity. This
        // is the load-bearing pin: any disagreement is a bug.
        assert_eq!(
            nbe_outcome.is_ok(),
            trusted_outcome.is_ok(),
            "NbE/trusted-base disagreement: nbe={:?}, trusted={:?}",
            nbe_outcome,
            trusted_outcome,
        );
    }

    #[test]
    fn nbe_and_proof_checker_agree_on_identity_universe_0() {
        let cert = identity_universe_0();
        let nbe_outcome = verify_certificate(&cert);
        let trusted_outcome = cert.verify();
        assert_eq!(
            nbe_outcome.is_ok(),
            trusted_outcome.is_ok(),
            "NbE/trusted-base disagreement on identity_universe_0",
        );
    }

    #[test]
    fn nbe_rejects_universe_mismatch() {
        // Mismatched universe levels — both kernels must reject.
        let term = Term::universe(0);
        let claimed_type = Term::universe(0); // Wrong: should be Universe(1).
        let cert = Certificate {
            term,
            claimed_type,
            metadata: std::collections::BTreeMap::new(),
        };
        let nbe_outcome = verify_certificate(&cert);
        let trusted_outcome = cert.verify();
        assert!(nbe_outcome.is_err());
        assert!(trusted_outcome.is_err());
    }

    #[test]
    fn nbe_rejects_unbound_variable() {
        // Var(0) at empty context — neither kernel should accept.
        let term = Term::Var(0);
        let claimed_type = Term::universe(0);
        let cert = Certificate {
            term,
            claimed_type,
            metadata: std::collections::BTreeMap::new(),
        };
        assert!(verify_certificate(&cert).is_err());
        assert!(cert.verify().is_err());
    }

    // ----- NbE-specific structural invariants -----

    #[test]
    fn closure_apply_is_associative_with_eval() {
        // Closure { env: [], body: Var(0) }.apply(VUniverse(0))
        // should produce VUniverse(0). The env-shift in apply is
        // the load-bearing piece.
        let closure = Closure {
            env: vec![],
            body: Arc::new(Term::Var(0)),
        };
        let result = closure.apply(Value::VUniverse(Level::Concrete(0)));
        match result {
            Value::VUniverse(l) if l.as_concrete() == Some(0) => {}
            other => panic!("expected VUniverse(Concrete(0)), got {:?}", other),
        }
    }

    #[test]
    fn quote_uses_levels_not_indices() {
        // Verify that quote produces correct de Bruijn indices when
        // reading back a value with neutral variables. A neutral
        // at level 0 inside a binder at depth 1 should become Var(0).
        let neutral_at_level_0 = Value::VNeutral(Neutral::NVar(0));
        let term_at_depth_1 = quote(&neutral_at_level_0, 1);
        match term_at_depth_1 {
            Term::Var(0) => {}
            other => panic!("expected Var(0), got {:?}", other),
        }
    }

    #[test]
    fn nbe_context_extend_pushes_fresh_level() {
        let ctx = NbeContext::new();
        assert_eq!(ctx.level(), 0);
        let extended = ctx.extend(Value::VUniverse(Level::Concrete(0)));
        assert_eq!(extended.level(), 1);
        // The extended context's most-recent type binding is the
        // pushed value.
        let ty = extended.lookup(0).unwrap();
        assert!(matches!(ty, Value::VUniverse(l) if l.as_concrete() == Some(0)));
    }
}
