//! Projection from the fields of a *specialized* source `Equiv<T, A>`.
//!
//! The elaborator must resolve the two nominal record declarations, select
//! the family at the requested index and translate every field to core
//! terms. The kernel checks the resulting terms. It does not authenticate
//! record names, a VBC register, or a source-to-core translation.

use super::{GlueError, GlueIndex, app, bounded, lam, pi, refl};
use crate::{AxiomRegistry, Context, CoreTerm};

/// The four independently stored maps and the half-adjoint proof in Equiv.
/// This is untrusted input. No field may be inferred from another field.
#[derive(Debug)]
pub struct GlueEquivalence {
    /// Declared map from the fiber to the carrier.
    pub forward: CoreTerm,
    /// Declared map back to the fiber.
    pub backward: CoreTerm,
    /// Separately stored short forward map.
    pub fwd: CoreTerm,
    /// Separately stored short inverse map.
    pub bwd: CoreTerm,
    /// The nested IsEquiv record, including its own two maps.
    pub proof: GlueHalfAdjoint,
}

/// Fields of the specialized IsEquiv proof, before validation.
#[derive(Debug)]
pub struct GlueHalfAdjoint {
    /// Forward map referred to by the three paths.
    pub forward: CoreTerm,
    /// Inverse referred to by the three paths.
    pub inverse: CoreTerm,
    /// Path from forward(inverse(b)) to b at every carrier point.
    pub section: CoreTerm,
    /// Path from inverse(forward(t)) to t at every fiber point.
    pub retraction: CoreTerm,
    /// Triangle relating the two paths at every fiber point.
    pub coherence: CoreTerm,
}

impl GlueIndex<'_> {
    /// Check all fields of a specialized equivalence against this index
    /// before returning the total-face projection T -> A.
    ///
    /// Only the strict fragment is accepted. In particular, supplied paths
    /// must compute to the corresponding strict paths. There is no appeal
    /// to uniqueness of paths or to an axiom of proof irrelevance.
    pub fn unglue_from_equivalence(
        self,
        ctx: &Context,
        candidate: &GlueEquivalence,
    ) -> Result<CoreTerm, GlueError> {
        // The ordinary graph derivation checks the exact face, universes,
        // maps, both round trips and their canonical triangle. It also
        // bounds the four terms used to assemble types below.
        let projection = self.unglue_function(ctx)?;
        let Self {
            carrier: a,
            fiber: t,
            forward: f,
            inverse: g,
            ..
        } = self;
        let name = crate::infer::fresh_term_name(ctx, "equivalence", &[a, t, f, g], &[]);
        let x = CoreTerm::Var(name.clone());
        let forward = pi(&name, t, a.clone());
        let inverse = pi(&name, a, t.clone());
        let proof = &candidate.proof;
        for (role, field, expected, ty) in [
            ("forward", &candidate.forward, f, &forward),
            ("backward", &candidate.backward, g, &inverse),
            ("fwd", &candidate.fwd, f, &forward),
            ("bwd", &candidate.bwd, g, &inverse),
            ("proof.forward", &proof.forward, f, &forward),
            ("proof.inverse", &proof.inverse, g, &inverse),
        ] {
            check_field(ctx, role, field, expected, ty)?;
        }

        // In this fragment the supplied retraction computes to refl(t).
        // Thus ap(f, retraction(t)) computes to refl(f(t)). Compare the
        // actual coherence 2-cell with refl(refl(f(t))) only after both
        // 1-cells have been checked, in the original (unextended) context.
        let section = lam(&name, a, refl(x.clone()));
        let retraction = lam(&name, t, refl(x.clone()));
        let triangle = lam(&name, t, refl(refl(app(f, x))));
        for (role, field, expected) in [
            ("proof.section", &proof.section, &section),
            ("proof.retraction", &proof.retraction, &retraction),
            ("proof.coherence", &proof.coherence, &triangle),
        ] {
            let ty = crate::infer(ctx, expected, &AxiomRegistry::new())?;
            check_field(ctx, role, field, expected, &ty)?;
        }
        Ok(projection)
    }
}

// Checking the path formation rechecks both endpoint types. Reflexivity
// forces agreement on a generic input, not just at one selected point.
fn check_field(
    ctx: &Context,
    role: &'static str,
    field: &CoreTerm,
    expected: &CoreTerm,
    ty: &CoreTerm,
) -> Result<(), GlueError> {
    bounded(field)?;
    super::agreement(ctx, ty, field, expected).map_err(|source| GlueError::EquivalenceField {
        field: role,
        source,
    })?;
    Ok(())
}
