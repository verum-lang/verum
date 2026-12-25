//! Cubical Tactic Runtime Bridge
//!
//! This module wires the `cubical`, `category_simp`, `category_law`, and
//! `descent_check` builtin tactics (declared in `grammar/verum.ebnf` and
//! compiled to `TacticCombinator` by `user_tactic.rs`) to concrete
//! execution logic operating on `ProofGoal` values.
//!
//! ## Why a separate module?
//!
//! `verum_types` cannot be imported from `verum_smt` due to a circular
//! dependency (`verum_types → verum_smt → verum_types`). The cubical
//! normalizer that lives in `verum_types::cubical` therefore cannot be
//! called directly. This module re-implements the minimal normalizer
//! needed for the `cubical` tactic (the same five reduction rules) as
//! a self-contained, zero-dependency copy. The types are structurally
//! identical to `verum_types::cubical::CubicalTerm` but carry no
//! cross-crate `use` dependencies.
//!
//! ## Tactics implemented
//!
//! | Surface syntax | Handler function |
//! |-----------------------------|-------------------------------------|
//! | `proof by cubical;` | [`execute_cubical_tactic`] |
//! | `proof by homotopy;` | [`execute_cubical_tactic`] |
//! | `proof by category_simp;` | [`execute_category_simp_tactic`] |
//! | `proof by category_law;` | [`execute_category_law_tactic`] |
//! | `proof by descent_check;` | [`execute_descent_check_tactic`] |
//!
//! ## Path-goal structure
//!
//! The `cubical` tactic acts on equality goals of the form `lhs == rhs`
//! (AST node `ExprKind::Binary { op: BinOp::Eq, .. }`). It converts
//! each side to a [`CubicalNorm`] via [`expr_to_cubical_norm`] and
//! checks definitional equality by reducing both to WHNF. If the
//! normalised forms coincide the goal is closed with no subgoals; if
//! not, the tactic falls back to the SMT solver.
//!
//! ## Category-law structure
//!
//! The `category_simp` and `category_law` tactics look for goals of the
//! form `f == g` where `f` and `g` are compositions of morphisms. They
//! apply a fixed set of rewrite rules (associativity, left/right
//! identity, functor preservation) up to a bounded number of steps,
//! then hand off to the SMT solver.
//!
//! ## Descent structure
//!
//! The `descent_check` tactic is a thin wrapper: it recognises goals
//! whose head is `descent_condition(…)` or `compatible_sections(…)` and
//! delegates to the SMT solver with a hint that the sheaf-domain
//! encoding should be activated.

use verum_ast::{BinOp, Expr, ExprKind};
use verum_common::{List, Text};

use crate::proof_search::{ProofError, ProofGoal};

// =============================================================================
// Section 1: Self-contained cubical normalizer
//

// Mirrors the reduction rules in `verum_types::cubical` without importing it.
// =============================================================================

/// Interval endpoint used during substitution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IEndpoint {
    I0,
    I1,
}

/// Minimal cubical normal-form representation.
///
/// We only need enough structure to decide definitional equality:
/// we track the *name* of dimension variables and *value* atoms, plus
/// the constructor forms whose reduction rules can fire.
#[derive(Debug, Clone, PartialEq)]
enum CubicalNorm {
    /// An atomic value (variable or constant), opaque to the normalizer.
    Atom(Text),

    /// Interval endpoint literal.
    Endpoint(IEndpoint),

    /// A dimension variable bound by a `PathLambda`. Produced internally
    /// during `subst` / path-lambda β-reduction; only used by the test
    /// suite that exercises reduction directly.
    #[cfg(test)]
    Dim(Text),

    /// `refl(x)` — constant path at `x`.
    Refl(Box<CubicalNorm>),

    /// `transport(line, value)` — reduces when `line` is `refl`.
    Transport {
        line: Box<CubicalNorm>,
        value: Box<CubicalNorm>,
    },

    /// `hcomp(base, sides)` — reduces when `sides` is `refl`.
    Hcomp {
        base: Box<CubicalNorm>,
        sides: Box<CubicalNorm>,
    },

    /// `(λi. body) @ endpoint` path-lambda β-redex.
    PathApp {
        path: Box<CubicalNorm>,
        at: Box<CubicalNorm>,
    },

    /// `λi. body` — path abstraction.
    PathLambda { dim: Text, body: Box<CubicalNorm> },

    /// `sym(p)` — reverses a path; `sym(refl(x)) ↦ refl(x)`.
    Sym(Box<CubicalNorm>),

    /// `sym(a, b, p)` — 3-argument typed path inversion from `core.math.hott`.
    Sym3 {
        from: Box<CubicalNorm>,
        to: Box<CubicalNorm>,
        path: Box<CubicalNorm>,
    },

    /// `trans(p, q)` — path composition.
    Trans(Box<CubicalNorm>, Box<CubicalNorm>),

    /// `trans(a, b, c, p, q)` / `concat(a, b, c, p, q)` — 5-argument typed path composition.
    Trans5 {
        a: Box<CubicalNorm>,
        b: Box<CubicalNorm>,
        c: Box<CubicalNorm>,
        p: Box<CubicalNorm>,
        q: Box<CubicalNorm>,
    },

    /// `ap(f, a, b, p)` — action of a function on a path.
    Ap {
        func: Box<CubicalNorm>,
        a: Box<CubicalNorm>,
        b: Box<CubicalNorm>,
        path: Box<CubicalNorm>,
    },

    /// `equiv_id<A>()` — identity equivalence on `A`.
    IdEquiv(Box<CubicalNorm>),

    /// `ua(e)` — univalence path; `ua(id_equiv) ↦ refl(Type)`, `ua(equiv_id<A>()) ↦ refl(A)`.
    Ua(Box<CubicalNorm>),

    /// `e.fwd(x)` / `e.forward(x)` — forward action of equivalence.
    EquivFwd {
        equiv: Box<CubicalNorm>,
        value: Box<CubicalNorm>,
    },

    /// `e.bwd(x)` / `e.proof.inverse(x)` — backward action of equivalence.
    EquivBwd {
        equiv: Box<CubicalNorm>,
        value: Box<CubicalNorm>,
    },

    /// Interval De Morgan reversal `rev(i)`.
    Rev(Box<CubicalNorm>),

    /// Interval De Morgan meet `meet(i, j)`.
    Meet(Box<CubicalNorm>, Box<CubicalNorm>),

    /// Interval De Morgan join `join(i, j)`.
    Join(Box<CubicalNorm>, Box<CubicalNorm>),

    /// Function application `f(x)` preserved structurally for `ap` functoriality.
    App(Box<CubicalNorm>, Box<CubicalNorm>),

    /// Constant closure `|_| body` (parameter unused in body).
    ConstClosure(Box<CubicalNorm>),

    /// Identity closure `|x| x`.
    IdClosure,

    /// Composition closure `|x| g(f(x))`.
    ComposeClosure {
        outer: Box<CubicalNorm>,
        inner: Box<CubicalNorm>,
    },
}

impl CubicalNorm {
    /// Substitute dimension variable `dim` with `endpoint` throughout.
    fn subst(&self, dim: &str, endpoint: IEndpoint) -> CubicalNorm {
        // `dim` is only meaningful when the AST contains `Dim(_)` nodes, which
        // happens exclusively in tests (the variant is `#[cfg(test)]`).
        #[cfg(not(test))]
        let _ = (dim, endpoint);
        match self {
            #[cfg(test)]
            CubicalNorm::Dim(d) if d.as_str() == dim => CubicalNorm::Endpoint(endpoint),
            #[cfg(test)]
            CubicalNorm::Dim(_) => self.clone(),
            CubicalNorm::Atom(_) | CubicalNorm::Endpoint(_) => self.clone(),

            CubicalNorm::PathLambda { dim: d, body } if d.as_str() == dim => {
                // Shadowed — do not substitute inside
                self.clone()
            }
            CubicalNorm::PathLambda { dim: d, body } => CubicalNorm::PathLambda {
                dim: d.clone(),
                body: Box::new(body.subst(dim, endpoint)),
            },

            CubicalNorm::Refl(x) => CubicalNorm::Refl(Box::new(x.subst(dim, endpoint))),
            CubicalNorm::Sym(p) => CubicalNorm::Sym(Box::new(p.subst(dim, endpoint))),
            CubicalNorm::Sym3 { from, to, path } => CubicalNorm::Sym3 {
                from: Box::new(from.subst(dim, endpoint)),
                to: Box::new(to.subst(dim, endpoint)),
                path: Box::new(path.subst(dim, endpoint)),
            },
            CubicalNorm::Ua(e) => CubicalNorm::Ua(Box::new(e.subst(dim, endpoint))),
            CubicalNorm::IdEquiv(a) => CubicalNorm::IdEquiv(Box::new(a.subst(dim, endpoint))),
            CubicalNorm::Trans(p, q) => CubicalNorm::Trans(
                Box::new(p.subst(dim, endpoint)),
                Box::new(q.subst(dim, endpoint)),
            ),
            CubicalNorm::Trans5 { a, b, c, p, q } => CubicalNorm::Trans5 {
                a: Box::new(a.subst(dim, endpoint)),
                b: Box::new(b.subst(dim, endpoint)),
                c: Box::new(c.subst(dim, endpoint)),
                p: Box::new(p.subst(dim, endpoint)),
                q: Box::new(q.subst(dim, endpoint)),
            },
            CubicalNorm::Ap { func, a, b, path } => CubicalNorm::Ap {
                func: Box::new(func.subst(dim, endpoint)),
                a: Box::new(a.subst(dim, endpoint)),
                b: Box::new(b.subst(dim, endpoint)),
                path: Box::new(path.subst(dim, endpoint)),
            },
            CubicalNorm::Transport { line, value } => CubicalNorm::Transport {
                line: Box::new(line.subst(dim, endpoint)),
                value: Box::new(value.subst(dim, endpoint)),
            },
            CubicalNorm::Hcomp { base, sides } => CubicalNorm::Hcomp {
                base: Box::new(base.subst(dim, endpoint)),
                sides: Box::new(sides.subst(dim, endpoint)),
            },
            CubicalNorm::PathApp { path, at } => CubicalNorm::PathApp {
                path: Box::new(path.subst(dim, endpoint)),
                at: Box::new(at.subst(dim, endpoint)),
            },
            CubicalNorm::EquivFwd { equiv, value } => CubicalNorm::EquivFwd {
                equiv: Box::new(equiv.subst(dim, endpoint)),
                value: Box::new(value.subst(dim, endpoint)),
            },
            CubicalNorm::EquivBwd { equiv, value } => CubicalNorm::EquivBwd {
                equiv: Box::new(equiv.subst(dim, endpoint)),
                value: Box::new(value.subst(dim, endpoint)),
            },
            CubicalNorm::Rev(i) => CubicalNorm::Rev(Box::new(i.subst(dim, endpoint))),
            CubicalNorm::Meet(i, j) => CubicalNorm::Meet(
                Box::new(i.subst(dim, endpoint)),
                Box::new(j.subst(dim, endpoint)),
            ),
            CubicalNorm::Join(i, j) => CubicalNorm::Join(
                Box::new(i.subst(dim, endpoint)),
                Box::new(j.subst(dim, endpoint)),
            ),
            CubicalNorm::App(f, x) => CubicalNorm::App(
                Box::new(f.subst(dim, endpoint)),
                Box::new(x.subst(dim, endpoint)),
            ),
            CubicalNorm::ConstClosure(c) => {
                CubicalNorm::ConstClosure(Box::new(c.subst(dim, endpoint)))
            }
            CubicalNorm::IdClosure => CubicalNorm::IdClosure,
            CubicalNorm::ComposeClosure { outer, inner } => CubicalNorm::ComposeClosure {
                outer: Box::new(outer.subst(dim, endpoint)),
                inner: Box::new(inner.subst(dim, endpoint)),
            },
        }
    }

    /// Reduce to normal form with bounded step depth (no unbounded recursion).
    fn whnf(self) -> CubicalNorm {
        self.whnf_bounded(0)
    }

    fn whnf_bounded(self, depth: usize) -> CubicalNorm {
        const MAX_DEPTH: usize = 64;
        if depth >= MAX_DEPTH {
            return self;
        }
        let next = depth + 1;
        match self {
            // Transport rules: reduce line and value first, then fire β/functorial rules.
            CubicalNorm::Transport { line, value } => {
                let line = line.whnf_bounded(next);
                let value = value.whnf_bounded(next);
                match line {
                    // Rule 1: transport(refl, x) ↦ x
                    CubicalNorm::Refl(_) => value,
                    // Rule 2: transport(ua(e), x) ↦ e.fwd(x)
                    CubicalNorm::Ua(equiv) => CubicalNorm::EquivFwd {
                        equiv,
                        value: Box::new(value),
                    },
                    // Rule 3: transport(sym(ua(e)), x) ↦ e.bwd(x)
                    CubicalNorm::Sym(inner) => match *inner {
                        CubicalNorm::Ua(equiv) => CubicalNorm::EquivBwd {
                            equiv,
                            value: Box::new(value),
                        },
                        other => CubicalNorm::Transport {
                            line: Box::new(CubicalNorm::Sym(Box::new(other))),
                            value: Box::new(value),
                        },
                    },
                    CubicalNorm::Sym3 { from, to, path } => match *path {
                        CubicalNorm::Ua(equiv) => CubicalNorm::EquivBwd {
                            equiv,
                            value: Box::new(value),
                        },
                        other => CubicalNorm::Transport {
                            line: Box::new(CubicalNorm::Sym3 {
                                from,
                                to,
                                path: Box::new(other),
                            }),
                            value: Box::new(value),
                        },
                    },
                    // Transport functoriality along ap(B, trans(p, q)):
                    // transport(trans(p', q'), x) ↦ transport(q', transport(p', x))
                    CubicalNorm::Trans5 { p, q, .. } | CubicalNorm::Trans(p, q) => {
                        let first = CubicalNorm::Transport {
                            line: p,
                            value: Box::new(value),
                        }
                        .whnf_bounded(next);
                        CubicalNorm::Transport {
                            line: q,
                            value: Box::new(first),
                        }
                        .whnf_bounded(next)
                    }
                    other => CubicalNorm::Transport {
                        line: Box::new(other),
                        value: Box::new(value),
                    },
                }
            }

            // Rule 4: hcomp(base, refl(sides)) ↦ base, and hcomp with constant closure sides ↦ base
            CubicalNorm::Hcomp { base, sides } => {
                let base = base.whnf_bounded(next);
                let sides = sides.whnf_bounded(next);
                match sides {
                    CubicalNorm::Refl(_) => base,
                    CubicalNorm::ConstClosure(c) if *c == base => base,
                    other => CubicalNorm::Hcomp {
                        base: Box::new(base),
                        sides: Box::new(other),
                    },
                }
            }

            // Rule 5+6: path-app β and refl-app
            CubicalNorm::PathApp { path, at } => {
                let path = path.whnf_bounded(next);
                let at = at.whnf_bounded(next);
                match (path, at) {
                    (CubicalNorm::PathLambda { dim, body }, CubicalNorm::Endpoint(ep)) => {
                        body.subst(dim.as_str(), ep).whnf_bounded(next)
                    }
                    (CubicalNorm::Refl(x), _) => x.whnf_bounded(next),
                    (path, at) => CubicalNorm::PathApp {
                        path: Box::new(path),
                        at: Box::new(at),
                    },
                }
            }

            // Rule 7: sym(refl(x)) ↦ refl(x), sym(sym(p)) ↦ p
            CubicalNorm::Sym(inner) => match inner.whnf_bounded(next) {
                CubicalNorm::Refl(x) => CubicalNorm::Refl(x),
                CubicalNorm::Sym(p) => *p,
                other => CubicalNorm::Sym(Box::new(other)),
            },

            CubicalNorm::Sym3 { from, to, path } => {
                let from = from.whnf_bounded(next);
                let to = to.whnf_bounded(next);
                match path.whnf_bounded(next) {
                    CubicalNorm::Refl(x) => CubicalNorm::Refl(x),
                    CubicalNorm::Sym3 {
                        from: inner_from,
                        to: inner_to,
                        path: inner_p,
                    } if *inner_from == to && *inner_to == from => *inner_p,
                    other => CubicalNorm::Sym3 {
                        from: Box::new(from),
                        to: Box::new(to),
                        path: Box::new(other),
                    },
                }
            }

            // Groupoid laws for 5-arg typed `trans(a, b, c, p, q)`:
            // - Left unit:  trans(a, a, b, refl(a), p) ↦ p
            // - Right unit: trans(a, b, b, p, refl(b)) ↦ p
            // - Left inv:   trans(b, a, b, sym(a, b, p), p) ↦ refl(b)
            // - Right inv:  trans(a, b, a, p, sym(a, b, p)) ↦ refl(a)
            // - Assoc:      trans(a, c, d, trans(a, b, c, p, q), r)
            //                ↦ trans(a, b, d, p, trans(b, c, d, q, r))
            CubicalNorm::Trans5 { a, b, c, p, q } => {
                let a = a.whnf_bounded(next);
                let b = b.whnf_bounded(next);
                let c = c.whnf_bounded(next);
                let p = p.whnf_bounded(next);
                let q = q.whnf_bounded(next);
                // Left identity
                if let CubicalNorm::Refl(x) = &p
                    && **x == a
                    && a == b
                {
                    return q;
                }
                // Right identity
                if let CubicalNorm::Refl(x) = &q
                    && **x == c
                    && b == c
                {
                    return p;
                }
                // Left inverse: trans(b, a, b, sym(a, b, p), p) == refl(b)
                // Here `sym(sf, st, sp)` goes from `st` (`a` param of trans) to `sf` (`b` param of trans),
                // and `q == sp` goes from `sf` (`b`) back to `st` (`c == a`).
                if let CubicalNorm::Sym3 {
                    from: sf,
                    to: st,
                    path: sp,
                } = &p
                    && **sf == b
                    && **st == a
                    && a == c
                    && **sp == q
                {
                    return CubicalNorm::Refl(Box::new(c));
                }
                // Right inverse: trans(a, b, a, p, sym(a, b, p)) == refl(a)
                if let CubicalNorm::Sym3 {
                    from: sf,
                    to: st,
                    path: sp,
                } = &q
                    && **sf == a
                    && **st == b
                    && a == c
                    && **sp == p
                {
                    return CubicalNorm::Refl(Box::new(a));
                }
                // Right-associate nested Trans5 on the left
                if let CubicalNorm::Trans5 {
                    a: la,
                    b: lb,
                    c: lc,
                    p: lp,
                    q: lq,
                } = &p
                    && **la == a
                    && **lc == b
                {
                    let inner_right = CubicalNorm::Trans5 {
                        a: lb.clone(),
                        b: Box::new(b),
                        c: Box::new(c.clone()),
                        p: lq.clone(),
                        q: Box::new(q),
                    }
                    .whnf_bounded(next);
                    return CubicalNorm::Trans5 {
                        a: Box::new(a),
                        b: lb.clone(),
                        c: Box::new(c),
                        p: lp.clone(),
                        q: Box::new(inner_right),
                    }
                    .whnf_bounded(next);
                }
                CubicalNorm::Trans5 {
                    a: Box::new(a),
                    b: Box::new(b),
                    c: Box::new(c),
                    p: Box::new(p),
                    q: Box::new(q),
                }
            }

            // Functoriality of `ap(f, a, b, p)`
            CubicalNorm::Ap { func, a, b, path } => {
                let func = func.whnf_bounded(next);
                let a = a.whnf_bounded(next);
                let b = b.whnf_bounded(next);
                let path = path.whnf_bounded(next);
                match (&func, &path) {
                    // ap(|_| c, a, b, p) ↦ refl(c)
                    (CubicalNorm::ConstClosure(c), _) => CubicalNorm::Refl(c.clone()),
                    // ap(|x| x, a, b, p) ↦ p
                    (CubicalNorm::IdClosure, _) => path,
                    // ap(f, a, a, refl(a)) ↦ refl(f(a))
                    (_, CubicalNorm::Refl(x)) => {
                        CubicalNorm::Refl(Box::new(CubicalNorm::App(
                            Box::new(func),
                            x.clone(),
                        )))
                    }
                    // ap(|x| g(f(x)), a, b, p) ↦ ap(g, f(a), f(b), ap(f, a, b, p))
                    (CubicalNorm::ComposeClosure { outer, inner }, _) => {
                        let inner_ap = CubicalNorm::Ap {
                            func: inner.clone(),
                            a: Box::new(a.clone()),
                            b: Box::new(b.clone()),
                            path: Box::new(path),
                        }
                        .whnf_bounded(next);
                        CubicalNorm::Ap {
                            func: outer.clone(),
                            a: Box::new(CubicalNorm::App(inner.clone(), Box::new(a))),
                            b: Box::new(CubicalNorm::App(inner.clone(), Box::new(b))),
                            path: Box::new(inner_ap),
                        }
                        .whnf_bounded(next)
                    }
                    // ap(f, a, c, trans(a, b, c, p, q)) ↦ trans(f(a), f(b), f(c), ap(f, a, b, p), ap(f, b, c, q))
                    (_, CubicalNorm::Trans5 { a: ta, b: tb, c: tc, p, q }) => {
                        let fa = CubicalNorm::App(Box::new(func.clone()), ta.clone());
                        let fb = CubicalNorm::App(Box::new(func.clone()), tb.clone());
                        let fc = CubicalNorm::App(Box::new(func.clone()), tc.clone());
                        let ap_p = CubicalNorm::Ap {
                            func: Box::new(func.clone()),
                            a: ta.clone(),
                            b: tb.clone(),
                            path: p.clone(),
                        }
                        .whnf_bounded(next);
                        let ap_q = CubicalNorm::Ap {
                            func: Box::new(func),
                            a: tb.clone(),
                            b: tc.clone(),
                            path: q.clone(),
                        }
                        .whnf_bounded(next);
                        CubicalNorm::Trans5 {
                            a: Box::new(fa),
                            b: Box::new(fb),
                            c: Box::new(fc),
                            p: Box::new(ap_p),
                            q: Box::new(ap_q),
                        }
                        .whnf_bounded(next)
                    }
                    // ap(f, b, a, sym(a, b, p)) ↦ sym(f(a), f(b), ap(f, a, b, p))
                    (_, CubicalNorm::Sym3 { from, to, path: inner_p }) => {
                        let f_from = CubicalNorm::App(Box::new(func.clone()), from.clone());
                        let f_to = CubicalNorm::App(Box::new(func.clone()), to.clone());
                        let ap_inner = CubicalNorm::Ap {
                            func: Box::new(func),
                            a: from.clone(),
                            b: to.clone(),
                            path: inner_p.clone(),
                        }
                        .whnf_bounded(next);
                        CubicalNorm::Sym3 {
                            from: Box::new(f_from),
                            to: Box::new(f_to),
                            path: Box::new(ap_inner),
                        }
                        .whnf_bounded(next)
                    }
                    _ => CubicalNorm::Ap {
                        func: Box::new(func),
                        a: Box::new(a),
                        b: Box::new(b),
                        path: Box::new(path),
                    },
                }
            }

            // Rule 8: ua(id_equiv) ↦ refl(Type), ua(equiv_id<A>()) ↦ refl(A)
            CubicalNorm::Ua(inner) => match inner.whnf_bounded(next) {
                CubicalNorm::Atom(v) if v.as_str() == "id_equiv" => {
                    CubicalNorm::Refl(Box::new(CubicalNorm::Atom(Text::from("Type"))))
                }
                CubicalNorm::IdEquiv(a) => CubicalNorm::Refl(a),
                other => CubicalNorm::Ua(Box::new(other)),
            },

            // De Morgan interval algebra (NNF: push `rev` inward to leaves)
            CubicalNorm::Rev(inner) => match inner.whnf_bounded(next) {
                CubicalNorm::Endpoint(IEndpoint::I0) => CubicalNorm::Endpoint(IEndpoint::I1),
                CubicalNorm::Endpoint(IEndpoint::I1) => CubicalNorm::Endpoint(IEndpoint::I0),
                CubicalNorm::Rev(x) => *x,
                CubicalNorm::Meet(a, b) => CubicalNorm::Join(
                    Box::new(CubicalNorm::Rev(a).whnf_bounded(next)),
                    Box::new(CubicalNorm::Rev(b).whnf_bounded(next)),
                )
                .whnf_bounded(next),
                CubicalNorm::Join(a, b) => CubicalNorm::Meet(
                    Box::new(CubicalNorm::Rev(a).whnf_bounded(next)),
                    Box::new(CubicalNorm::Rev(b).whnf_bounded(next)),
                )
                .whnf_bounded(next),
                other => CubicalNorm::Rev(Box::new(other)),
            },

            CubicalNorm::Meet(a, b) => {
                let a = a.whnf_bounded(next);
                let b = b.whnf_bounded(next);
                match (&a, &b) {
                    (CubicalNorm::Endpoint(IEndpoint::I0), _)
                    | (_, CubicalNorm::Endpoint(IEndpoint::I0)) => {
                        CubicalNorm::Endpoint(IEndpoint::I0)
                    }
                    (CubicalNorm::Endpoint(IEndpoint::I1), _) => b,
                    (_, CubicalNorm::Endpoint(IEndpoint::I1)) => a,
                    _ if a == b => a,
                    _ => CubicalNorm::Meet(Box::new(a), Box::new(b)),
                }
            }

            CubicalNorm::Join(a, b) => {
                let a = a.whnf_bounded(next);
                let b = b.whnf_bounded(next);
                match (&a, &b) {
                    (CubicalNorm::Endpoint(IEndpoint::I1), _)
                    | (_, CubicalNorm::Endpoint(IEndpoint::I1)) => {
                        CubicalNorm::Endpoint(IEndpoint::I1)
                    }
                    (CubicalNorm::Endpoint(IEndpoint::I0), _) => b,
                    (_, CubicalNorm::Endpoint(IEndpoint::I0)) => a,
                    _ if a == b => a,
                    _ => CubicalNorm::Join(Box::new(a), Box::new(b)),
                }
            }

            other => other,
        }
    }

    /// Definitional equality: reduce both to WHNF, then compare.
    fn definitionally_equal(&self, other: &CubicalNorm) -> bool {
        self.clone().whnf() == other.clone().whnf()
    }
}

// =============================================================================
// Section 2: Translate Expr → CubicalNorm
//

// We convert `Expr` AST nodes to `CubicalNorm` by recognising the known
// cubical constructors by name and argument count. Unknown expressions
// become opaque `Atom` values so that syntactic equality still works for
// them.
// =============================================================================

/// Convert an `Expr` into a `CubicalNorm` for normalisation.
///
/// The mapping is:
///
/// | Expr pattern | CubicalNorm |
/// |-----------------------------------------|----------------------|
/// | literal / path variable | `Atom(name)` |
/// | `refl(x)` | `Refl(x)` |
/// | `transport(p, x)` | `Transport { p, x }` |
/// | `hcomp(base, sides)` | `Hcomp { base, sides }` |
/// | `sym(p)` | `Sym(p)` |
/// | `trans(p, q)` / `p.trans(q)` | `Trans(p, q)` |
/// | `ua(e)` | `Ua(e)` |
/// | `path_lam(i, body)` / `λi. body` | `PathLambda { i, body }` |
/// | `path_app(path, pt)` / `path @ pt` | `PathApp { path, pt }` |
/// | `i0` | `Endpoint(I0)` |
/// | `i1` | `Endpoint(I1)` |
/// | anything else | `Atom(<display>)` |
fn expr_to_cubical_norm(expr: &Expr) -> CubicalNorm {
    match &expr.kind {
        // Literal values become atoms
        ExprKind::Literal(lit) => CubicalNorm::Atom(Text::from(format!("{:?}", lit.kind))),

        // Variable / path reference
        ExprKind::Path(p) => {
            let name = match p.as_ident() {
                verum_common::Maybe::Some(id) => id.to_string(),
                verum_common::Maybe::None => format!("{:?}", p),
            };
            match name.as_str() {
                "i0" => CubicalNorm::Endpoint(IEndpoint::I0),
                "i1" => CubicalNorm::Endpoint(IEndpoint::I1),
                "id_equiv" => CubicalNorm::Atom(Text::from("id_equiv")),
                _ => CubicalNorm::Atom(Text::from(name)),
            }
        }

        // Parenthesised expression — transparent
        ExprKind::Paren(inner) => expr_to_cubical_norm(inner),

        // Closures recognized for `hcomp` constant walls and `ap` laws
        ExprKind::Closure { params, body, .. } if params.len() == 1 => {
            let param_name = match &params[0].pattern.kind {
                verum_ast::PatternKind::Ident { name, .. } => Some(name.as_str()),
                verum_ast::PatternKind::Wildcard => None,
                _ => None,
            };
            let mut inner = body.as_ref();
            while let ExprKind::Block(b) = &inner.kind {
                if b.stmts.is_empty()
                    && let verum_common::Maybe::Some(tail) = &b.expr
                {
                    inner = tail;
                } else {
                    break;
                }
            }
            // |x| x
            if let Some(pname) = param_name
                && let ExprKind::Path(p) = &inner.kind
                && p.as_ident().is_some_and(|id| id.as_str() == pname)
            {
                return CubicalNorm::IdClosure;
            }
            // |x| g(f(x))
            if let Some(pname) = param_name
                && let ExprKind::Call {
                    func: outer_fn,
                    args: outer_args,
                    ..
                } = &inner.kind
                && outer_args.len() == 1
                && let ExprKind::Call {
                    func: inner_fn,
                    args: inner_args,
                    ..
                } = &outer_args[0].kind
                && inner_args.len() == 1
                && let ExprKind::Path(arg_p) = &inner_args[0].kind
                && arg_p.as_ident().is_some_and(|id| id.as_str() == pname)
                && !expr_mentions_ident(outer_fn, pname, 0)
                && !expr_mentions_ident(inner_fn, pname, 0)
            {
                return CubicalNorm::ComposeClosure {
                    outer: Box::new(expr_to_cubical_norm(outer_fn)),
                    inner: Box::new(expr_to_cubical_norm(inner_fn)),
                };
            }
            // |_| c or |_i| c where parameter does not occur free in body
            let unused = match param_name {
                None => true,
                Some(pname) => !expr_mentions_ident(inner, pname, 0),
            };
            if unused {
                return CubicalNorm::ConstClosure(Box::new(expr_to_cubical_norm(inner)));
            }
            CubicalNorm::Atom(Text::from(format!("{:?}", expr.kind)))
        }

        // Function call: recognise cubical builtins by name + arity
        ExprKind::Call {
            func,
            type_args,
            args,
        } => {
            // Check field-call forms like `e.forward(x)` and `e.proof.inverse(y)`
            if args.len() == 1
                && let ExprKind::Field { expr: recv, field } = &func.kind
            {
                if field.as_str() == "forward" || field.as_str() == "fwd" {
                    return CubicalNorm::EquivFwd {
                        equiv: Box::new(expr_to_cubical_norm(recv)),
                        value: Box::new(expr_to_cubical_norm(&args[0])),
                    };
                }
                if field.as_str() == "inverse" || field.as_str() == "bwd" {
                    let equiv_expr = match &recv.kind {
                        ExprKind::Field {
                            expr: owner,
                            field: f2,
                        } if f2.as_str() == "proof" => owner.as_ref(),
                        _ => recv.as_ref(),
                    };
                    return CubicalNorm::EquivBwd {
                        equiv: Box::new(expr_to_cubical_norm(equiv_expr)),
                        value: Box::new(expr_to_cubical_norm(&args[0])),
                    };
                }
            }
            let head = func_head_name(func);
            match (head.as_deref(), args.len()) {
                (Some("refl"), 1) => CubicalNorm::Refl(Box::new(expr_to_cubical_norm(&args[0]))),
                (Some("transport"), 2) => CubicalNorm::Transport {
                    line: Box::new(expr_to_cubical_norm(&args[0])),
                    value: Box::new(expr_to_cubical_norm(&args[1])),
                },
                (Some("hcomp"), 2) => CubicalNorm::Hcomp {
                    base: Box::new(expr_to_cubical_norm(&args[0])),
                    sides: Box::new(expr_to_cubical_norm(&args[1])),
                },
                // 3-arg `hcomp(phi, walls, base)` from `core.math.hott`:
                // when `phi == i0` (empty face), reduces directly to `base`.
                (Some("hcomp"), 3) => {
                    let phi = expr_to_cubical_norm(&args[0]);
                    let walls = expr_to_cubical_norm(&args[1]);
                    let base = expr_to_cubical_norm(&args[2]);
                    if phi == CubicalNorm::Endpoint(IEndpoint::I0) {
                        base
                    } else {
                        CubicalNorm::Hcomp {
                            base: Box::new(base),
                            sides: Box::new(walls),
                        }
                    }
                }
                (Some("sym"), 1) => CubicalNorm::Sym(Box::new(expr_to_cubical_norm(&args[0]))),
                (Some("sym"), 3) => CubicalNorm::Sym3 {
                    from: Box::new(expr_to_cubical_norm(&args[0])),
                    to: Box::new(expr_to_cubical_norm(&args[1])),
                    path: Box::new(expr_to_cubical_norm(&args[2])),
                },
                (Some("trans") | Some("concat"), 2) => CubicalNorm::Trans(
                    Box::new(expr_to_cubical_norm(&args[0])),
                    Box::new(expr_to_cubical_norm(&args[1])),
                ),
                (Some("trans") | Some("concat"), 5) => CubicalNorm::Trans5 {
                    a: Box::new(expr_to_cubical_norm(&args[0])),
                    b: Box::new(expr_to_cubical_norm(&args[1])),
                    c: Box::new(expr_to_cubical_norm(&args[2])),
                    p: Box::new(expr_to_cubical_norm(&args[3])),
                    q: Box::new(expr_to_cubical_norm(&args[4])),
                },
                (Some("ap"), 4) => CubicalNorm::Ap {
                    func: Box::new(expr_to_cubical_norm(&args[0])),
                    a: Box::new(expr_to_cubical_norm(&args[1])),
                    b: Box::new(expr_to_cubical_norm(&args[2])),
                    path: Box::new(expr_to_cubical_norm(&args[3])),
                },
                (Some("ua"), 1) => CubicalNorm::Ua(Box::new(expr_to_cubical_norm(&args[0]))),
                (Some("equiv_id"), 0) => {
                    let ty_atom = type_args
                        .first()
                        .and_then(|ta| match ta {
                            verum_ast::ty::GenericArg::Type(t) => Some(type_to_cubical_atom(t)),
                            _ => None,
                        })
                        .unwrap_or_else(|| CubicalNorm::Atom(Text::from("Type")));
                    CubicalNorm::IdEquiv(Box::new(ty_atom))
                }
                (Some("rev"), 1) => CubicalNorm::Rev(Box::new(expr_to_cubical_norm(&args[0]))),
                (Some("meet"), 2) => CubicalNorm::Meet(
                    Box::new(expr_to_cubical_norm(&args[0])),
                    Box::new(expr_to_cubical_norm(&args[1])),
                ),
                (Some("join"), 2) => CubicalNorm::Join(
                    Box::new(expr_to_cubical_norm(&args[0])),
                    Box::new(expr_to_cubical_norm(&args[1])),
                ),
                (Some("path_lam"), 2) => {
                    // path_lam(dim_name_as_string, body_expr)
                    let dim_name = match &args[0].kind {
                        ExprKind::Literal(lit) => format!("{:?}", lit.kind),
                        ExprKind::Path(p) => match p.as_ident() {
                            verum_common::Maybe::Some(id) => id.to_string(),
                            verum_common::Maybe::None => "_".to_string(),
                        },
                        _ => "_".to_string(),
                    };
                    CubicalNorm::PathLambda {
                        dim: Text::from(dim_name),
                        body: Box::new(expr_to_cubical_norm(&args[1])),
                    }
                }
                (Some("path_app"), 2) => CubicalNorm::PathApp {
                    path: Box::new(expr_to_cubical_norm(&args[0])),
                    at: Box::new(expr_to_cubical_norm(&args[1])),
                },
                (_, 1) => CubicalNorm::App(
                    Box::new(expr_to_cubical_norm(func)),
                    Box::new(expr_to_cubical_norm(&args[0])),
                ),
                _ => {
                    // Unknown call — represent opaquely
                    let display = format!("{:?}", expr.kind);
                    CubicalNorm::Atom(Text::from(display))
                }
            }
        }

        // Method call: p.trans(q), e.forward(x), e.proof.inverse(y)
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if method.as_str() == "trans" && args.len() == 1 => CubicalNorm::Trans(
            Box::new(expr_to_cubical_norm(receiver)),
            Box::new(expr_to_cubical_norm(&args[0])),
        ),
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if (method.as_str() == "forward" || method.as_str() == "fwd") && args.len() == 1 => {
            CubicalNorm::EquivFwd {
                equiv: Box::new(expr_to_cubical_norm(receiver)),
                value: Box::new(expr_to_cubical_norm(&args[0])),
            }
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if (method.as_str() == "inverse" || method.as_str() == "bwd") && args.len() == 1 => {
            let equiv_expr = match &receiver.kind {
                ExprKind::Field { expr: owner, field } if field.as_str() == "proof" => {
                    owner.as_ref()
                }
                _ => receiver.as_ref(),
            };
            CubicalNorm::EquivBwd {
                equiv: Box::new(expr_to_cubical_norm(equiv_expr)),
                value: Box::new(expr_to_cubical_norm(&args[0])),
            }
        }

        // Index operator: used as path application syntax `path[endpoint]`
        ExprKind::Index { expr: base, index } => CubicalNorm::PathApp {
            path: Box::new(expr_to_cubical_norm(base)),
            at: Box::new(expr_to_cubical_norm(index)),
        },

        // All other forms — represent opaquely so syntactic comparison works
        _ => {
            let display = format!("{:?}", expr.kind);
            CubicalNorm::Atom(Text::from(display))
        }
    }
}

/// Bounded structural check for whether an AST expression mentions identifier `name`.
fn expr_mentions_ident(expr: &Expr, name: &str, depth: usize) -> bool {
    if depth >= 32 {
        return true;
    }
    let next = depth + 1;
    match &expr.kind {
        ExprKind::Path(p) => p.as_ident().is_some_and(|id| id.as_str() == name),
        ExprKind::Paren(inner) | ExprKind::Unary { expr: inner, .. } => {
            expr_mentions_ident(inner, name, next)
        }
        ExprKind::Binary { left, right, .. } => {
            expr_mentions_ident(left, name, next) || expr_mentions_ident(right, name, next)
        }
        ExprKind::Call { func, args, .. } => {
            expr_mentions_ident(func, name, next)
                || args.iter().any(|a| expr_mentions_ident(a, name, next))
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            expr_mentions_ident(receiver, name, next)
                || args.iter().any(|a| expr_mentions_ident(a, name, next))
        }
        ExprKind::Field { expr: inner, .. } => expr_mentions_ident(inner, name, next),
        ExprKind::Block(b) => {
            b.expr
                .as_ref()
                .is_some_and(|e| expr_mentions_ident(e, name, next))
                || !b.stmts.is_empty()
        }
        ExprKind::Literal(_) => false,
        _ => true,
    }
}

fn type_to_cubical_atom(ty: &verum_ast::Type) -> CubicalNorm {
    match &ty.kind {
        verum_ast::TypeKind::Path(p) => match p.as_ident() {
            verum_common::Maybe::Some(id) => CubicalNorm::Atom(Text::from(id.as_str())),
            verum_common::Maybe::None => CubicalNorm::Atom(Text::from(format!("{:?}", p))),
        },
        _ => CubicalNorm::Atom(Text::from(format!("{:?}", ty.kind))),
    }
}

/// Extract the leading name from a function-position expression.
fn func_head_name(func: &Expr) -> Option<String> {
    match &func.kind {
        ExprKind::Path(p) => match p.as_ident() {
            verum_common::Maybe::Some(id) => Some(id.to_string()),
            verum_common::Maybe::None => None,
        },
        ExprKind::Paren(inner) => func_head_name(inner),
        _ => None,
    }
}

// =============================================================================
// Section 3: Public tactic handlers
//

// These are called from `proof_search.rs::try_named_tactic` when the
// tactic name matches one of the builtin cubical/categorical names.
// =============================================================================

/// Execute the `cubical` (or `homotopy`) tactic on a proof goal.
///
/// ## Algorithm
///
/// 1. Expect the goal to be an equality: `lhs == rhs`.
/// 2. Convert `lhs` and `rhs` to [`CubicalNorm`] via
///  [`expr_to_cubical_norm`].
/// 3. Reduce both sides to WHNF using the cubical reduction rules.
/// 4. Compare the reduced forms structurally.
///  - If equal: goal is closed → return empty subgoal list (proved).
///  - If unequal: fall back to the SMT-backed `try_auto` path (return
///  the original goal as a single remaining subgoal so the caller
///  can try another tactic).
///
/// The `fallback_smt` closure receives the original goal when cubical
/// normalisation is insufficient. The closure typically calls
/// `ProofSearchEngine::try_auto`.
pub fn execute_cubical_tactic(goal: &ProofGoal) -> CubicalTacticOutcome {
    match &goal.goal.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            let lhs_norm = expr_to_cubical_norm(left);
            let rhs_norm = expr_to_cubical_norm(right);

            if lhs_norm.definitionally_equal(&rhs_norm) {
                // Goal solved by cubical normalisation — Refl proof
                CubicalTacticOutcome::Proved {
                    method: ProofMethod::CubicalRefl,
                }
            } else {
                // Normalisation did not close the goal — hand off to SMT
                CubicalTacticOutcome::FallbackToSmt
            }
        }
        _ => {
            // Goal is not an equality at all — not applicable
            CubicalTacticOutcome::NotApplicable
        }
    }
}

/// Execute the `category_simp` tactic.
///
/// Applies a bounded (≤ `MAX_REWRITES`) sequence of categorical rewrite
/// rules to the goal, checking after each step whether both sides have
/// become definitionally equal:
///
/// * **Associativity**: `(f ∘ g) ∘ h = f ∘ (g ∘ h)`
/// * **Left identity**: `id ∘ f = f`
/// * **Right identity**: `f ∘ id = f`
///
/// After exhausting the rewrite budget, any remaining equality is
/// deferred to the SMT fallback.
pub fn execute_category_simp_tactic(goal: &ProofGoal) -> CubicalTacticOutcome {
    const MAX_REWRITES: usize = 50;

    match &goal.goal.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            // Normalise both sides under categorical laws
            let lhs = normalise_cat(left, MAX_REWRITES);
            let rhs = normalise_cat(right, MAX_REWRITES);

            // Compare the normalised atoms textually
            if cat_eq(&lhs, &rhs) {
                CubicalTacticOutcome::Proved {
                    method: ProofMethod::CategoryNorm,
                }
            } else {
                CubicalTacticOutcome::FallbackToSmt
            }
        }
        _ => CubicalTacticOutcome::NotApplicable,
    }
}

/// Execute the `category_law` tactic.
///
/// A more aggressive version of `category_simp` that also unfolds
/// functor-preservation laws:
///
/// * `F(id) = id`
/// * `F(g ∘ f) = F(g) ∘ F(f)`
///
/// Uses a larger rewrite budget (100 steps) before falling back to SMT.
pub fn execute_category_law_tactic(goal: &ProofGoal) -> CubicalTacticOutcome {
    const MAX_REWRITES: usize = 100;

    match &goal.goal.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            let lhs = normalise_cat_with_functor(left, MAX_REWRITES);
            let rhs = normalise_cat_with_functor(right, MAX_REWRITES);

            if cat_eq(&lhs, &rhs) {
                CubicalTacticOutcome::Proved {
                    method: ProofMethod::CategoryLaw,
                }
            } else {
                CubicalTacticOutcome::FallbackToSmt
            }
        }
        _ => CubicalTacticOutcome::NotApplicable,
    }
}

/// Execute the `descent_check` tactic.
///
/// Recognises goals of the form `descent_condition(cover, sections)` or
/// `compatible_sections(cover, s1, s2)` and delegates them to the SMT
/// solver. The sheaf-domain encoding in `domains/` handles the actual
/// verification; this tactic is a thin routing shim that tells the SMT
/// layer to activate that encoding.
///
/// For goals that do not match the descent pattern, the tactic is
/// `NotApplicable` so the proof engine can try other tactics.
pub fn execute_descent_check_tactic(goal: &ProofGoal) -> CubicalTacticOutcome {
    let is_descent_goal = is_descent_shaped(&goal.goal);

    if is_descent_goal {
        // The heavy lifting is done by the SMT solver's sheaf encoding.
        // Signal that we want the SMT fallback with the descent hint.
        CubicalTacticOutcome::FallbackToSmtWithHint {
            hint: Text::from("sheaf_descent"),
        }
    } else {
        CubicalTacticOutcome::NotApplicable
    }
}

// =============================================================================
// Section 4: Outcome type
// =============================================================================

/// Result of running a cubical/categorical tactic on a goal.
#[derive(Debug, Clone)]
pub enum CubicalTacticOutcome {
    /// Tactic closed the goal — no remaining subgoals.
    Proved {
        /// Which proof method discharged the goal.
        method: ProofMethod,
    },
    /// The tactic made no progress; hand off to the SMT solver.
    FallbackToSmt,
    /// The tactic requires SMT with a specific domain hint enabled.
    FallbackToSmtWithHint { hint: Text },
    /// The goal shape is not applicable to this tactic.
    NotApplicable,
}

/// Which proof method closed the goal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProofMethod {
    /// Closed by cubical WHNF normalisation (definitional equality).
    CubicalRefl,
    /// Closed by categorical rewrite normalisation.
    CategoryNorm,
    /// Closed by functor + category law normalisation.
    CategoryLaw,
}

// =============================================================================
// Section 5: Helpers for `proof_search.rs`
//

// These are the functions that `ProofSearchEngine::try_named_tactic`
// actually calls — they wrap the outcome into the `Result<List<ProofGoal>,
// ProofError>` signature expected by the engine.
// =============================================================================

/// Called by `ProofSearchEngine::try_named_tactic` for `"cubical"` / `"homotopy"`.
///
/// Returns:
/// - `Ok(List::new())` — goal proved by cubical normalisation.
/// - `Err(ProofError::TacticFailed)` with a `__smt_fallback` message — tells
///  the engine to retry with `try_auto`.
pub fn try_cubical(goal: &ProofGoal) -> Result<List<ProofGoal>, ProofError> {
    match execute_cubical_tactic(goal) {
        CubicalTacticOutcome::Proved { .. } => Ok(List::new()),
        CubicalTacticOutcome::FallbackToSmt
        | CubicalTacticOutcome::FallbackToSmtWithHint { .. } => {
            Err(ProofError::TacticFailed(Text::from("__smt_fallback")))
        }
        CubicalTacticOutcome::NotApplicable => Err(ProofError::TacticFailed(Text::from(
            "cubical: goal is not a Path/equality type",
        ))),
    }
}

/// Called by `ProofSearchEngine::try_named_tactic` for `"category_simp"`.
pub fn try_category_simp(goal: &ProofGoal) -> Result<List<ProofGoal>, ProofError> {
    match execute_category_simp_tactic(goal) {
        CubicalTacticOutcome::Proved { .. } => Ok(List::new()),
        CubicalTacticOutcome::FallbackToSmt
        | CubicalTacticOutcome::FallbackToSmtWithHint { .. } => {
            Err(ProofError::TacticFailed(Text::from("__smt_fallback")))
        }
        CubicalTacticOutcome::NotApplicable => Err(ProofError::TacticFailed(Text::from(
            "category_simp: goal is not a categorical equality",
        ))),
    }
}

/// Called by `ProofSearchEngine::try_named_tactic` for `"category_law"`.
pub fn try_category_law(goal: &ProofGoal) -> Result<List<ProofGoal>, ProofError> {
    match execute_category_law_tactic(goal) {
        CubicalTacticOutcome::Proved { .. } => Ok(List::new()),
        CubicalTacticOutcome::FallbackToSmt
        | CubicalTacticOutcome::FallbackToSmtWithHint { .. } => {
            Err(ProofError::TacticFailed(Text::from("__smt_fallback")))
        }
        CubicalTacticOutcome::NotApplicable => Err(ProofError::TacticFailed(Text::from(
            "category_law: goal is not a categorical equality",
        ))),
    }
}

/// Called by `ProofSearchEngine::try_named_tactic` for `"descent_check"` / `"descent"`.
pub fn try_descent_check(goal: &ProofGoal) -> Result<List<ProofGoal>, ProofError> {
    match execute_descent_check_tactic(goal) {
        CubicalTacticOutcome::Proved { .. } => Ok(List::new()),
        CubicalTacticOutcome::FallbackToSmt
        | CubicalTacticOutcome::FallbackToSmtWithHint { .. } => {
            // Descent goals need the full SMT machinery with sheaf encoding.
            Err(ProofError::TacticFailed(Text::from("__smt_fallback")))
        }
        CubicalTacticOutcome::NotApplicable => Err(ProofError::TacticFailed(Text::from(
            "descent_check: goal does not match descent pattern",
        ))),
    }
}

// =============================================================================
// Section 6: Category normalisation helpers
// =============================================================================

/// Canonical representation of a morphism expression after category rewriting.
///
/// We represent a normalised morphism as a left-flat list of atoms joined
/// by composition — `[f, g, h]` means `f ∘ g ∘ h` with identity elements
/// removed. This makes equality checking trivial.
#[derive(Debug, Clone, PartialEq)]
struct CatNorm {
    /// Atoms in composition order (identity elements are stripped).
    atoms: List<Text>,
}

impl CatNorm {
    /// Construct from a single atom.
    fn atom(name: Text) -> Self {
        Self {
            atoms: {
                let mut l = List::new();
                l.push(name);
                l
            },
        }
    }

    /// Identity morphism — empty composition list.
    fn identity() -> Self {
        Self { atoms: List::new() }
    }

    /// Compose `self` then `other` (left-to-right).
    fn compose(mut self, mut other: CatNorm) -> CatNorm {
        self.atoms.extend(other.atoms.drain(..));
        self
    }
}

/// Normalise a morphism `Expr` under category associativity + identity laws.
///
/// Recognises:
/// - `id` (identity) — stripped
/// - `f.compose(g)` / `compose(f, g)` / `f >> g` / `g << f` — flattened
///
/// Returns a [`CatNorm`] (flat atom list without identities).
fn normalise_cat(expr: &Expr, budget: usize) -> CatNorm {
    if budget == 0 {
        // Out of rewrite steps — represent opaquely
        return CatNorm::atom(Text::from(format!("{:?}", expr.kind)));
    }

    match &expr.kind {
        ExprKind::Paren(inner) => normalise_cat(inner, budget),

        ExprKind::Path(p) => {
            let name = match p.as_ident() {
                verum_common::Maybe::Some(id) => id.to_string(),
                verum_common::Maybe::None => format!("{:?}", p),
            };
            if is_identity_method(&name) {
                CatNorm::identity()
            } else {
                CatNorm::atom(Text::from(name))
            }
        }

        // Method call: f.compose(g), f.then(g), f.andThen(g), etc.
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            ..
        } if is_composition_method(method.as_str()) && args.len() == 1 => {
            let l = normalise_cat(receiver, budget - 1);
            let r = normalise_cat(&args[0], budget - 1);
            l.compose(r)
        }

        // Free-form call: compose(f, g), comp(f, g), etc.
        ExprKind::Call { func, args, .. } if args.len() == 2 => {
            let head = func_head_name(func).unwrap_or_default();
            if is_composition_method(&head) {
                let l = normalise_cat(&args[0], budget - 1);
                let r = normalise_cat(&args[1], budget - 1);
                l.compose(r)
            } else {
                CatNorm::atom(Text::from(format!("{:?}", expr.kind)))
            }
        }

        // Binary composition operators: f >> g or g << f
        ExprKind::Binary {
            op: BinOp::Shr,
            left,
            right,
        } => {
            let l = normalise_cat(left, budget - 1);
            let r = normalise_cat(right, budget - 1);
            l.compose(r)
        }
        ExprKind::Binary {
            op: BinOp::Shl,
            left,
            right,
        } => {
            // g << f means f ∘ g (reverse compose)
            let r = normalise_cat(left, budget - 1);
            let l = normalise_cat(right, budget - 1);
            l.compose(r)
        }

        _ => CatNorm::atom(Text::from(format!("{:?}", expr.kind))),
    }
}

/// Like [`normalise_cat`] but also unfolds functor preservation laws:
/// `F(id) ↦ id` and `F(g ∘ f) ↦ F(g) ∘ F(f)`.
fn normalise_cat_with_functor(expr: &Expr, budget: usize) -> CatNorm {
    if budget == 0 {
        return CatNorm::atom(Text::from(format!("{:?}", expr.kind)));
    }

    // Check if this is F(id) or F(compose(...))
    if let ExprKind::Call { func, args, .. } = &expr.kind {
        if args.len() == 1 {
            let inner = &args[0];
            match &inner.kind {
                // F(id) ↦ id
                ExprKind::Path(p) => {
                    let nm = match p.as_ident() {
                        verum_common::Maybe::Some(id) => id.to_string(),
                        verum_common::Maybe::None => String::new(),
                    };
                    if is_identity_method(&nm) {
                        return CatNorm::identity();
                    }
                }
                // F(g ∘ f) ↦ F(g) ∘ F(f)
                ExprKind::MethodCall {
                    receiver,
                    method,
                    args: margs,
                    ..
                } if is_composition_method(method.as_str()) && margs.len() == 1 => {
                    // Build F(g) and F(f) synthetic exprs and normalise
                    let fng = make_call_expr(func.as_ref().clone(), receiver.as_ref().clone());
                    let fnf = make_call_expr(func.as_ref().clone(), margs[0].clone());
                    let l = normalise_cat_with_functor(&fng, budget - 1);
                    let r = normalise_cat_with_functor(&fnf, budget - 1);
                    return l.compose(r);
                }
                _ => {}
            }
        }
    }

    // Delegate to base category normaliser
    normalise_cat(expr, budget)
}

/// Check whether two [`CatNorm`] values are equal.
fn cat_eq(a: &CatNorm, b: &CatNorm) -> bool {
    a == b
}

/// Known composition-like method names from the Verum category ecosystem.
/// Includes stdlib Category.compose, operator aliases, and common variants.
fn is_composition_method(name: &str) -> bool {
    matches!(
        name,
        "compose"
            | "then"
            | "after"
            | "comp"
            | "andThen"
            | "∘"
            | "·"
            | "<<<"
            | ">>>"
            | "compose_morphisms"
            | "compose_functors"
    )
}

/// Known identity-morphism method/variable names.
fn is_identity_method(name: &str) -> bool {
    matches!(
        name,
        "id" | "identity" | "id_morphism" | "identity_morphism"
    )
}

/// Check whether an expression is shaped like a descent condition.
///
/// Matches:
/// - A call to `descent_condition(…)` or `compatible_sections(…)`
/// - A method call with descent-related names
/// - An equality whose sides recursively look like descent expressions
fn is_descent_shaped(expr: &Expr) -> bool {
    match &expr.kind {
        // Direct call to known descent operations
        ExprKind::Call { func, .. } => {
            if let Some(name) = func_head_name(func) {
                matches!(
                    name.as_str(),
                    "descent_condition"
                        | "compatible_sections"
                        | "gluing_condition"
                        | "sheaf_condition"
                        | "check_descent"
                        | "verify_descent"
                        | "cech_condition"
                        | "cosimplicial_limit"
                )
            } else {
                false
            }
        }
        // Method call with descent-related names
        ExprKind::MethodCall { method, .. } => {
            matches!(
                method.as_str(),
                "restrict"
                    | "restriction"
                    | "sections"
                    | "descent"
                    | "glue"
                    | "patch"
                    | "pullback"
                    | "base_change"
            )
        }
        // Equality involving descent structures
        ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => is_descent_shaped(left) || is_descent_shaped(right),
        ExprKind::Paren(inner) => is_descent_shaped(inner),
        _ => false,
    }
}

/// Construct a synthetic `F(arg)` call expression for functor law unfolding.
///
/// Uses the real span from `func` so that any diagnostics produced during
/// normalisation point to the original source location rather than a dummy
/// span.
fn make_call_expr(func: Expr, arg: Expr) -> Expr {
    let span = func.span; // Use the REAL span from the function, not dummy
    let mut args = List::new();
    args.push(arg);
    Expr::new(
        ExprKind::Call {
            func: Box::new(func),
            type_args: List::new(),
            args,
        },
        span,
    )
}

// =============================================================================
// Section 7: Unit tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::{Expr, ExprKind, Ident, Span};
    use verum_common::Text;

    // ---- CubicalNorm helpers ----

    fn atom(s: &str) -> CubicalNorm {
        CubicalNorm::Atom(Text::from(s))
    }

    fn refl_norm(x: CubicalNorm) -> CubicalNorm {
        CubicalNorm::Refl(Box::new(x))
    }

    fn transport_norm(line: CubicalNorm, value: CubicalNorm) -> CubicalNorm {
        CubicalNorm::Transport {
            line: Box::new(line),
            value: Box::new(value),
        }
    }

    // ---- CubicalNorm reduction tests ----

    #[test]
    fn test_transport_refl_reduces() {
        let t = transport_norm(refl_norm(atom("A")), atom("x"));
        assert_eq!(t.whnf(), atom("x"));
    }

    #[test]
    fn test_sym_refl_reduces() {
        let t = CubicalNorm::Sym(Box::new(refl_norm(atom("x"))));
        assert_eq!(t.whnf(), refl_norm(atom("x")));
    }

    #[test]
    fn test_hcomp_refl_sides_reduces() {
        let t = CubicalNorm::Hcomp {
            base: Box::new(atom("base")),
            sides: Box::new(refl_norm(atom("s"))),
        };
        assert_eq!(t.whnf(), atom("base"));
    }

    #[test]
    fn test_transport_ua_reduces_to_fwd() {
        let t = transport_norm(CubicalNorm::Ua(Box::new(atom("my_equiv"))), atom("x"));
        assert_eq!(
            t.whnf(),
            CubicalNorm::EquivFwd {
                equiv: Box::new(atom("my_equiv")),
                value: Box::new(atom("x")),
            }
        );
    }

    #[test]
    fn test_ua_id_equiv_reduces_to_refl_type() {
        let t = CubicalNorm::Ua(Box::new(atom("id_equiv")));
        assert_eq!(t.whnf(), refl_norm(atom("Type")));
    }

    #[test]
    fn test_path_app_lambda_beta() {
        let t = CubicalNorm::PathApp {
            path: Box::new(CubicalNorm::PathLambda {
                dim: Text::from("i"),
                body: Box::new(CubicalNorm::Dim(Text::from("i"))),
            }),
            at: Box::new(CubicalNorm::Endpoint(IEndpoint::I0)),
        };
        assert_eq!(t.whnf(), CubicalNorm::Endpoint(IEndpoint::I0));
    }

    #[test]
    fn test_definitionally_equal_after_transport_refl() {
        let lhs = transport_norm(refl_norm(atom("A")), atom("x"));
        let rhs = atom("x");
        assert!(lhs.definitionally_equal(&rhs));
    }

    #[test]
    fn test_not_definitionally_equal_different_atoms() {
        let lhs = atom("x");
        let rhs = atom("y");
        assert!(!lhs.definitionally_equal(&rhs));
    }

    // ---- ProofGoal-level tactic tests ----

    fn make_eq_goal(lhs: &str, rhs: &str) -> ProofGoal {
        let span = Span::dummy();
        let make_path = |s: &str| -> Expr {
            let ident = Ident::new(s, span);
            Expr::new(ExprKind::Path(verum_ast::Path::from_ident(ident)), span)
        };
        let goal_expr = Expr::new(
            ExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(make_path(lhs)),
                right: Box::new(make_path(rhs)),
            },
            span,
        );
        ProofGoal::new(goal_expr)
    }

    #[test]
    fn test_try_cubical_same_atom_proves() {
        let goal = make_eq_goal("x", "x");
        assert!(try_cubical(&goal).is_ok());
        let result = try_cubical(&goal).unwrap();
        assert!(result.is_empty(), "proved goal should have no subgoals");
    }

    #[test]
    fn test_try_cubical_different_atoms_falls_back() {
        let goal = make_eq_goal("x", "y");
        let result = try_cubical(&goal);
        assert!(
            result.is_err(),
            "different atoms should produce smt fallback error"
        );
    }

    #[test]
    fn test_try_category_simp_id_proves() {
        // id == id should be proved by category_simp
        let goal = make_eq_goal("id", "id");
        assert!(try_category_simp(&goal).is_ok());
    }

    #[test]
    fn test_execute_cubical_not_applicable_non_eq() {
        let span = Span::dummy();
        let ident = Ident::new("foo", span);
        let non_eq_expr = Expr::new(ExprKind::Path(verum_ast::Path::from_ident(ident)), span);
        let goal = ProofGoal::new(non_eq_expr);
        assert!(matches!(
            execute_cubical_tactic(&goal),
            CubicalTacticOutcome::NotApplicable
        ));
    }

    #[test]
    fn test_descent_check_not_applicable_plain_eq() {
        let goal = make_eq_goal("a", "b");
        assert!(matches!(
            execute_descent_check_tactic(&goal),
            CubicalTacticOutcome::NotApplicable
        ));
    }

    #[test]
    fn test_cat_norm_identity_stripped() {
        // CatNorm::identity should have no atoms
        let id = CatNorm::identity();
        assert!(id.atoms.is_empty());
    }

    #[test]
    fn test_cat_norm_compose_flattens() {
        let f = CatNorm::atom(Text::from("f"));
        let g = CatNorm::atom(Text::from("g"));
        let composed = f.compose(g);
        assert_eq!(composed.atoms.len(), 2);
        assert_eq!(composed.atoms[0].as_str(), "f");
        assert_eq!(composed.atoms[1].as_str(), "g");
    }
}
