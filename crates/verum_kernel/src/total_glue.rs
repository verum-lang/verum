//! Derived strict Glue rules for a total face or a finite partial cover.
//!
//! The caller supplies a well-formed lexical context and a scoped canonical
//! cofibration, as for Context::entails_face. A surface elaborator must check
//! dimension names before normalizing the face. On a total face Glue reduces
//! to the fiber. We retain a checked graph over the chosen base so projection
//! can be replayed by the ordinary Pi, Sigma and Path rules.
//!
//! Only strict isomorphisms are supported. This does not assign a typing or
//! reduction rule to arbitrary CoreTerm::Glue, arbitrary dependent equivalences or VBC values.
//! GlueCover checks a finite partial system by restriction to each wall
//! and comparison on all nonempty intersections. Its introductions can be
//! rechecked after interval substitution or application to a term argument.

use crate::{
    AxiomRegistry, Context, CoreTerm, FaceFormula, KernelError, UniverseLevel, infer, normalize,
    verify_full,
};
use thiserror::Error;
use verum_common::{Heap, List, Text};

mod equivalence;
mod partial;
pub use equivalence::{GlueEquivalence, GlueHalfAdjoint};
pub use partial::{GlueAgreement, GlueCover, PartialGlue};

/// Failure to derive a strict Glue rule.
#[derive(Debug, Error)]
pub enum GlueError {
    /// A contradictory context would prove every face.
    #[error("the current face assumptions are contradictory")]
    EmptyContext,
    /// The requested finite system exceeds the checked face limits.
    #[error("Glue face or cover exceeds the finite rule's size limit")]
    CoverLimit,
    /// The domain of the cover and the requested face must coincide.
    #[error("the Glue walls do not exactly cover the requested face")]
    Coverage,
    /// A restriction may imply the union without implying any one wall.
    #[error("the requested subface is not contained in a single Glue wall")]
    NoSingleWall,
    /// Empty faces have no elements to supply.
    #[error("an unreachable Glue wall cannot supply boundary evidence")]
    EmptyWall,
    /// Every wall requires one point.
    #[error("expected exactly one Glue point per wall")]
    PointCount,
    /// A partial face requires a system of walls.
    #[error("the current context does not imply the Glue face")]
    PartialFace,
    /// The specialized fiber and base must be small at the same level.
    #[error("expected Glue carrier and fiber at the same closed universe level")]
    Universe,
    /// Restricted input fragment, checked before recursive kernel operations.
    #[error("term outside the bounded Pi/Sigma/Path fragment of strict Glue")]
    UnsupportedTerm,
    /// The expected family, face or maps changed after construction.
    #[error("the Glue indices differ from the introduction")]
    IndexMismatch,
    /// The target context does not support the proposed substitution.
    #[error("incompatible lexical or face context for Glue substitution")]
    ContextMismatch,
    /// A field in the specialized equivalence failed its typed equality.
    #[error("invalid strict Glue equivalence field `{field}`: {source}")]
    EquivalenceField {
        /// Path within the source equivalence.
        field: &'static str,
        /// Failed ordinary judgment.
        #[source]
        source: KernelError,
    },
    /// An ordinary typing or dimension judgment failed.
    #[error(transparent)]
    Kernel(#[from] KernelError),
}

/// Exact indices of a single fiber, already specialized at this face.
/// A fiber may itself be an application T(i) in the lexical context.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GlueIndex<'a> {
    /// Face which must hold in the context of this wall.
    pub face: &'a FaceFormula,
    /// Base type A.
    pub carrier: &'a CoreTerm,
    /// Fiber type T.
    pub fiber: &'a CoreTerm,
    /// Candidate f : T → A.
    pub forward: &'a CoreTerm,
    /// Candidate g : A → T.
    pub inverse: &'a CoreTerm,
}

/// Only a checked introduction can supply a receiver for unglue.
/// The context and indices stay fixed for the lifetime of the derivation.
#[derive(Debug)]
pub struct TotalGlue<'a> {
    ctx: &'a Context,
    index: GlueIndex<'a>,
    graph: CoreTerm,
    pair: CoreTerm,
    binder: Text,
}

const MAX_DEPTH: usize = 16;
const MAX_NODES: usize = 256;

// Pi and Sigma formation retain the maximum of the component levels.
// Preserve that syntax for overlap replay. The level order alone cannot
// prove closure: it is reflexive even on variables, and Prop is a lower
// bound. Bound both the traversal and the subsequent order judgments.
fn closed_level(
    ctx: &Context,
    ty: &CoreTerm,
    axioms: &AxiomRegistry,
) -> Result<UniverseLevel, GlueError> {
    use UniverseLevel::*;
    let CoreTerm::Universe(level) = infer(ctx, ty, axioms)? else {
        return Err(GlueError::Universe);
    };
    let mut pending = List::new();
    pending.push((&level, 0));
    let mut nodes = 0;
    while let Some((part, depth)) = pending.pop() {
        nodes += 1;
        if depth > MAX_DEPTH || nodes > MAX_NODES {
            return Err(GlueError::UnsupportedTerm);
        }
        match part {
            Concrete(_) => {}
            Succ(inner) => pending.push((inner.as_ref(), depth + 1)),
            Max(a, b) => {
                pending.push((a.as_ref(), depth + 1));
                pending.push((b.as_ref(), depth + 1));
            }
            Prop | Variable(_) => return Err(GlueError::Universe),
        }
    }
    // In particular, Succ(MAX) cannot be admitted by comparing it to itself.
    if !crate::infer::level_at_most(&level, &Concrete(u32::MAX)) {
        return Err(KernelError::UniverseLevelOverflow { level: u32::MAX }.into());
    }
    Ok(level)
}

// Keep the recursive kernel calls and cloning below a small, fixed input
// depth. Traversal itself must reject arbitrarily deep inputs iteratively.
fn bounded(term: &CoreTerm) -> Result<(), GlueError> {
    use CoreTerm::*;
    let mut pending = List::new();
    pending.push((term, 0));
    let mut count = 0;
    while let Some((node, depth)) = pending.pop() {
        count += 1;
        if depth > MAX_DEPTH || count > MAX_NODES {
            return Err(GlueError::UnsupportedTerm);
        }
        let mut push = |child| pending.push((child, depth + 1));
        match node {
            Var(_) | Universe(UniverseLevel::Concrete(_)) => {}
            Lam {
                domain: a, body: b, ..
            }
            | Pi {
                domain: a,
                codomain: b,
                ..
            }
            | Sigma {
                fst_ty: a,
                snd_ty: b,
                ..
            }
            | Pair(a, b)
            | App(a, b) => {
                push(a.as_ref());
                push(b.as_ref());
            }
            PathTy { carrier, lhs, rhs } => {
                push(carrier.as_ref());
                push(lhs.as_ref());
                push(rhs.as_ref());
            }
            Fst(a) | Snd(a) | Refl(a) => push(a.as_ref()),
            _ => return Err(GlueError::UnsupportedTerm),
        }
    }
    Ok(())
}

fn app(f: &CoreTerm, x: CoreTerm) -> CoreTerm {
    CoreTerm::App(Heap::new(f.clone()), Heap::new(x))
}

fn refl(x: CoreTerm) -> CoreTerm {
    CoreTerm::Refl(Heap::new(x))
}

fn path(ty: &CoreTerm, lhs: CoreTerm, rhs: CoreTerm) -> CoreTerm {
    CoreTerm::PathTy {
        carrier: Heap::new(ty.clone()),
        lhs: Heap::new(lhs),
        rhs: Heap::new(rhs),
    }
}

fn lam(binder: &Text, domain: &CoreTerm, body: CoreTerm) -> CoreTerm {
    CoreTerm::Lam {
        binder: binder.clone(),
        domain: Heap::new(domain.clone()),
        body: Heap::new(body),
    }
}

fn pi(binder: &Text, domain: &CoreTerm, codomain: CoreTerm) -> CoreTerm {
    CoreTerm::Pi {
        binder: binder.clone(),
        domain: Heap::new(domain.clone()),
        codomain: Heap::new(codomain),
    }
}

fn agreement(
    ctx: &Context,
    carrier: &CoreTerm,
    left: &CoreTerm,
    right: &CoreTerm,
) -> Result<(CoreTerm, CoreTerm), KernelError> {
    let goal = path(carrier, left.clone(), right.clone());
    let proof = refl(right.clone());
    verify_full(ctx, &proof, &goal, &AxiomRegistry::new())?;
    Ok((goal, proof))
}

impl<'a> GlueIndex<'a> {
    /// Derive unglue before a particular element has been supplied.
    /// Only on an entailed face does the input type reduce to the fiber T.
    /// Bind a fresh g : T and use its image f(g) as the boundary of its
    /// checked graph. Replaying the resulting lambda checks T → A without
    /// requiring an inhabitant of either type in the ambient context.
    ///
    /// The returned term is an ordinary function, not evidence of a Glue
    /// index. It cannot authorize a partial face or a raw Glue argument.
    pub fn unglue_function(self, ctx: &Context) -> Result<CoreTerm, GlueError> {
        let terms = [self.carrier, self.fiber, self.forward, self.inverse];
        // Bound traversal before collecting free names and copying the fiber.
        for term in terms {
            bounded(term)?;
        }
        let axioms = AxiomRegistry::new();
        closed_level(ctx, self.fiber, &axioms)?;
        let binder = crate::infer::fresh_term_name(ctx, "unglue", &terms, &[]);
        let local = ctx.extend(binder.clone(), self.fiber.clone());
        let point = CoreTerm::Var(binder.clone());
        let base = app(self.forward, point.clone());

        // Use the same face, universe, two-sided inverse, coherence and
        // graph checks as a concrete introduction. In particular, a map
        // that merely has the correct domain and codomain is insufficient.
        let graph = self.introduce(&local, &point, &base)?;
        let term = lam(&binder, self.fiber, graph.unglue(self)?);
        let goal = pi(&binder, self.fiber, self.carrier.clone());
        verify_full(ctx, &term, &goal, &axioms)?;
        Ok(term)
    }

    /// Check the strict equivalence and the graph value (t, refl(a)).
    /// This rule accepts Pi/Sigma/Path syntax with at most 256 nodes and
    /// nesting depth 16 per input. The checking registry is empty.
    pub fn introduce(
        self,
        ctx: &'a Context,
        point: &CoreTerm,
        base: &CoreTerm,
    ) -> Result<TotalGlue<'a>, GlueError> {
        if !ctx.entails_face(self.face)? {
            return Err(GlueError::PartialFace);
        }
        if ctx.face_assumption().is_bottom() {
            return Err(GlueError::EmptyContext);
        }
        let Self {
            carrier: a,
            fiber: t,
            forward: f,
            inverse: g,
            ..
        } = self;
        for term in [a, t, f, g, point, base] {
            bounded(term)?;
        }
        let axioms = AxiomRegistry::new();
        let carrier = closed_level(ctx, a, &axioms)?;
        let fiber = closed_level(ctx, t, &axioms)?;
        if !crate::infer::level_at_most(&carrier, &fiber)
            || !crate::infer::level_at_most(&fiber, &carrier)
        {
            return Err(GlueError::Universe);
        }
        // All free names in the types have already been scoped. The maps,
        // point and base are checked in the original context before binding.
        let binder = crate::infer::fresh_term_name(ctx, "glue", &[a, t, f, g, point, base], &[]);
        let x = CoreTerm::Var(binder.clone());
        let check = |term: &CoreTerm, ty: &CoreTerm| verify_full(ctx, term, ty, &axioms);
        check(f, &pi(&binder, t, a.clone()))?;
        check(g, &pi(&binder, a, t.clone()))?;

        // Both equations must hold at a generic variable, independently
        // of the supplied point. Their actual witnesses are reflexivity.
        let section = lam(&binder, a, refl(x.clone()));
        let retraction = lam(&binder, t, refl(x.clone()));
        let round_trip = |ty, outer, inner| {
            pi(
                &binder,
                ty,
                path(ty, app(outer, app(inner, x.clone())), x.clone()),
            )
        };
        check(&section, &round_trip(a, f, g))?;
        check(&retraction, &round_trip(t, g, f))?;

        // For precisely this checked retraction, ap(f, refl(x)) computes
        // to refl(f(x)). Check it against the composite endpoints AND
        // against section(f(x)) in the iterated path type.
        let fx = app(f, x.clone());
        let endpoints = path(a, app(f, app(g, fx.clone())), fx.clone());
        let CoreTerm::Refl(endpoint) = normalize(&app(&retraction, x.clone())) else {
            return Err(GlueError::UnsupportedTerm);
        };
        let ap = refl(app(f, *endpoint));
        let triangle = path(&endpoints, ap.clone(), app(&section, fx));
        check(&lam(&binder, t, refl(ap)), &pi(&binder, t, triangle))?;

        check(point, t)?;
        check(base, a)?;
        let graph = CoreTerm::Sigma {
            binder: binder.clone(),
            fst_ty: Heap::new(t.clone()),
            snd_ty: Heap::new(path(a, app(f, x), base.clone())),
        };
        let pair = CoreTerm::Pair(Heap::new(point.clone()), Heap::new(refl(base.clone())));
        check(&pair, &graph)?;
        Ok(TotalGlue {
            ctx,
            index: self,
            graph,
            pair,
            binder,
        })
    }
}

impl TotalGlue<'_> {
    /// Derive (λ h : Σ(t:T). Path<A>(f(t), a). f(fst h)) (t, refl(a)).
    /// The returned unreduced term retains its graph for independent replay.
    pub fn unglue(&self, expected: GlueIndex<'_>) -> Result<CoreTerm, GlueError> {
        if self.index != expected {
            return Err(GlueError::IndexMismatch);
        }
        let receiver = CoreTerm::Var(self.binder.clone());
        let body = app(self.index.forward, CoreTerm::Fst(Heap::new(receiver)));
        let projection = lam(&self.binder, &self.graph, body);
        let term = app(&projection, self.pair.clone());
        verify_full(self.ctx, &term, self.index.carrier, &AxiomRegistry::new())?;
        Ok(term)
    }
}
