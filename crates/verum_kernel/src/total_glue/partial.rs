//! Strict Glue on a finite cover of a scoped face. Each wall specializes
//! to the total rule in its own context. Ordinary terms do not contain
//! dimension expressions. Walls vary over the cover. All agreements
//! are judgmental and checked by reflexivity in the restricted context.

use super::{GlueError, GlueIndex, bounded, closed_level, path, pi, refl};
use crate::{AxiomRegistry, Context, CoreTerm, FaceFormula, verify_full};
use verum_common::{Heap, List, Maybe};

mod substitution;

/// A single base type over the ambient context, with a finite system of
/// strictly equivalent fibers. The union of the walls must equal the face
/// under the current assumptions. Wall order is part of the index.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct GlueCover<'a> {
    /// Domain of the partial system.
    pub face: &'a FaceFormula,
    /// Ambient carrier, shared exactly by each wall.
    pub carrier: &'a CoreTerm,
    /// Scoped subfaces with their fibers and both maps.
    pub walls: &'a [GlueIndex<'a>],
}

/// Opaque evidence of a checked partial introduction. The ambient term
/// and each independently checked boundary projection remain distinct.
#[derive(Debug)]
pub struct PartialGlue<'a> {
    ctx: &'a Context,
    index: GlueCover<'a>,
    base: CoreTerm,
    // Retain checked inputs for replay. Never derive them by inspecting
    // the syntax of a reduced projection.
    points: List<CoreTerm>,
    projections: List<CoreTerm>,
    // Keep the most recent substitution square, never the history of its
    // inputs. A direct introduction has no predecessor.
    substitution: Maybe<Heap<GlueAgreement>>,
}

/// Replayable ordinary terms under the requested face assumption.
/// This output carries no authority to construct a PartialGlue.
#[derive(Debug)]
pub struct GlueAgreement {
    /// Projection of the restricted wall or the substituted projection
    /// of the source system, before reducing it.
    pub projection: CoreTerm,
    /// Path from this term to the base or to the recomputed projection.
    pub goal: CoreTerm,
    /// Reflexivity checked against both endpoints.
    pub proof: CoreTerm,
}

// Restrict Cartesian products before Context::assume_face creates them.
// The entire cover, not only an individual wall, has at most eight clauses.
const CLAUSES: usize = 8;
fn small(face: &FaceFormula) -> Result<(), GlueError> {
    if face.clauses().len() > CLAUSES || face.clauses().iter().any(|c| c.literals().len() > 16) {
        return Err(GlueError::CoverLimit);
    }
    Ok(())
}

fn agreement(
    ctx: &Context,
    carrier: &CoreTerm,
    left: &CoreTerm,
    right: &CoreTerm,
) -> Result<(CoreTerm, CoreTerm), GlueError> {
    let goal = path(carrier, left.clone(), right.clone());
    let proof = refl(right.clone());
    verify_full(ctx, &proof, &goal, &AxiomRegistry::new())?;
    Ok((goal, proof))
}

// Equality of the projected base alone is insufficient. On an overlap
// compare the actual type, BOTH directions and points at their own types.
fn overlap(
    ctx: &Context,
    universe: &CoreTerm,
    left: GlueIndex<'_>,
    right: GlueIndex<'_>,
    p: &CoreTerm,
    q: &CoreTerm,
) -> Result<(), GlueError> {
    let ctx = ctx.assume_face(left.face)?.assume_face(right.face)?;
    if ctx.face_assumption().is_bottom() {
        return Ok(());
    }
    let a = left.carrier;
    let t = left.fiber;
    let binder = crate::infer::fresh_term_name(&ctx, "overlap", &[a, t], &[]);
    agreement(&ctx, universe, t, right.fiber)?;
    agreement(
        &ctx,
        &pi(&binder, t, a.clone()),
        left.forward,
        right.forward,
    )?;
    agreement(
        &ctx,
        &pi(&binder, a, t.clone()),
        left.inverse,
        right.inverse,
    )?;
    agreement(&ctx, t, p, q)?;
    Ok(())
}

impl<'a> GlueCover<'a> {
    /// Check a global base and one point per wall. An empty face accepts
    /// exactly the empty system. Neither an inconsistent ambient context
    /// nor an unreachable supplied wall can establish an equivalence.
    ///
    /// Each canonical formula admits eight clauses with up to sixteen
    /// literals each, with eight clauses total across all walls. The term
    /// fragment and lexical context requirements are those of GlueIndex.
    pub fn introduce(
        self,
        ctx: &'a Context,
        points: &[CoreTerm],
        base: &CoreTerm,
    ) -> Result<PartialGlue<'a>, GlueError> {
        if ctx.face_assumption().is_bottom() {
            return Err(GlueError::EmptyContext);
        }
        if self.walls.len() != points.len() {
            return Err(GlueError::PointCount);
        }
        small(ctx.face_assumption())?;
        small(self.face)?;
        if self.walls.len() > CLAUSES {
            return Err(GlueError::CoverLimit);
        }
        let mut remaining = CLAUSES;
        for wall in self.walls {
            small(wall.face)?;
            remaining = remaining
                .checked_sub(wall.face.clauses().len())
                .ok_or(GlueError::CoverLimit)?;
            ctx.check_face(wall.face)?;
        }
        let restricted = ctx.assume_face(self.face)?;
        let union = FaceFormula::from_clauses(
            self.walls
                .iter()
                .flat_map(|w| w.face.clauses().iter().cloned()),
        );
        if !restricted.entails_face(&union)? {
            return Err(GlueError::Coverage);
        }

        // These judgments must hold outside every wall, including when
        // the domain is empty. A face-local check cannot discharge them.
        bounded(self.carrier)?;
        bounded(base)?;
        let registry = AxiomRegistry::new();
        let universe = CoreTerm::Universe(closed_level(ctx, self.carrier, &registry)?);
        verify_full(ctx, base, self.carrier, &registry)?;

        let mut projections = List::new();
        for (i, &wall) in self.walls.iter().enumerate() {
            let local = ctx.assume_face(wall.face)?;
            if local.face_assumption().is_bottom() {
                return Err(GlueError::EmptyWall);
            }
            if !local.entails_face(self.face)? {
                return Err(GlueError::Coverage);
            }
            bounded(wall.carrier)?;
            if wall.carrier != self.carrier {
                return Err(GlueError::IndexMismatch);
            }
            let projection = wall.introduce(&local, &points[i], base)?.unglue(wall)?;
            agreement(&local, self.carrier, &projection, base)?;
            for j in 0..i {
                overlap(ctx, &universe, self.walls[j], wall, &points[j], &points[i])?;
            }
            projections.push(projection);
        }
        Ok(PartialGlue {
            ctx,
            index: self,
            base: base.clone(),
            points: points.iter().cloned().collect(),
            projections,
            substitution: None,
        })
    }
}

impl PartialGlue<'_> {
    /// After instantiate or reindex, replay the path from the original
    /// projection under substitution to the projection of the rebuilt walls.
    pub fn substitution_agreement(&self) -> Option<&GlueAgreement> {
        self.substitution.as_deref()
    }

    /// Project an introduction at exactly the checked family. The global
    /// computation is the base. An entailed wall can compute directly by
    /// its graph. No term from a merely possible wall may escape.
    pub fn project(&self, expected: GlueCover<'_>) -> Result<CoreTerm, GlueError> {
        if self.index != expected {
            return Err(GlueError::IndexMismatch);
        }
        let mut result = &self.base;
        for (wall, projection) in self.index.walls.iter().zip(&self.projections) {
            if self.ctx.entails_face(wall.face)? {
                result = projection;
                break;
            }
        }
        verify_full(self.ctx, result, self.index.carrier, &AxiomRegistry::new())?;
        Ok(result.clone())
    }

    /// Restrict to a nonempty subface contained in one checked wall.
    /// A disjunction spanning several walls cannot select a branch.
    pub fn restrict(&self, face: &FaceFormula) -> Result<GlueAgreement, GlueError> {
        small(face)?;
        let local = self.ctx.assume_face(face)?;
        if local.face_assumption().is_bottom() {
            return Err(GlueError::EmptyContext);
        }
        for (wall, projection) in self.index.walls.iter().zip(&self.projections) {
            if local.entails_face(wall.face)? {
                let (goal, proof) = agreement(&local, self.index.carrier, projection, &self.base)?;
                return Ok(GlueAgreement {
                    projection: projection.clone(),
                    goal,
                    proof,
                });
            }
        }
        Err(GlueError::NoSingleWall)
    }
}
