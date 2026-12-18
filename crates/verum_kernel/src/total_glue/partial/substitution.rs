//! Substitution of a single coordinate in an already checked system.
//! Terms and dimensions have disjoint name spaces. Rebuild the graph at
//! its new indices rather than transporting an untyped projection.

use super::super::{lam, pi};
use super::{CLAUSES, GlueAgreement, GlueCover, GlueError, PartialGlue, agreement, bounded, small};
use crate::{AxiomRegistry, Context, CoreTerm, FaceFormula, IntervalExpr, substitute, verify_full};
use verum_common::{Heap, List, Text};

// A parameter of a checked family, not an arbitrary value cast to Glue.
struct BoundProjection<'a> {
    name: &'a str,
    domain: &'a CoreTerm,
    function: CoreTerm,
}

enum Image<'a> {
    Dimension(&'a str, &'a IntervalExpr),
    Parameter(&'a str, &'a CoreTerm),
}

impl Image<'_> {
    fn face(&self, face: &FaceFormula) -> Result<FaceFormula, GlueError> {
        let result = match self {
            Self::Dimension(name, expr) => face.substitute(name, expr),
            Self::Parameter(..) => face.clone(),
        };
        small(&result)?;
        Ok(result)
    }

    fn term(&self, term: &CoreTerm) -> Result<CoreTerm, GlueError> {
        let result = match self {
            Self::Dimension(..) => term.clone(),
            Self::Parameter(name, argument) => substitute(term, name, argument),
        };
        bounded(&result)?;
        Ok(result)
    }
}

// For e = join_j meet_k l_jk the face e=1 has one clause per j.
// The dual e=0 can need the product of the clause widths. Bound both
// before distributing, including when the resulting face simplifies.
fn check_size(expr: &IntervalExpr) -> Result<(), GlueError> {
    if expr.clauses().len() > CLAUSES {
        return Err(GlueError::CoverLimit);
    }
    let mut remaining = CLAUSES;
    for clause in expr.clauses() {
        remaining /= clause.len().max(1);
        if remaining == 0 {
            return Err(GlueError::CoverLimit);
        }
    }
    Ok(())
}

impl PartialGlue<'_> {
    /// Substitute an interval expression for one source dimension. The
    /// target must retain all other dimensions and the lexical context.
    /// The expected canonical cover lists every reachable wall in source
    /// order, even if two walls acquire identical face formulas.
    pub fn reindex<'b>(
        &self,
        target: &'b Context,
        dimension: &str,
        replacement: &IntervalExpr,
        expected: GlueCover<'b>,
    ) -> Result<PartialGlue<'b>, GlueError> {
        self.ctx
            .check_interval(&IntervalExpr::variable(dimension))?;
        check_size(replacement)?;
        target.check_interval(replacement)?;
        let image = Image::Dimension(dimension, replacement);
        self.check_target(
            target,
            self.ctx.term_bindings(),
            Some(dimension),
            &image.face(self.ctx.face_assumption())?,
        )?;
        // Ordinary terms in this fragment contain no dimension expressions.
        // A surviving face can still change which graph project() selects.
        self.replay(target, image, expected, self.project(self.index)?)
    }

    /// Abstract the checked section g(u) in Γ,u:U, obtaining the actual
    /// function λu. unglue(g(u)) : Πu:U. A(u) in Γ. Its body may use a
    /// graph only when the source context already entails that wall.
    /// A neutral partial Glue value without a checked system is not input.
    pub fn unglue_function(
        &self,
        target: &Context,
        expected: GlueCover<'_>,
    ) -> Result<CoreTerm, GlueError> {
        Ok(self.bind_projection(target, expected)?.function)
    }

    /// Apply an open system in Γ,u:U to a checked argument in Γ. The last
    /// parameter must be fresh in Γ. Ordinary substitution avoids capture
    /// in types, maps and elements, leaving dimension names unchanged.
    pub fn instantiate<'b>(
        &self,
        target: &'b Context,
        argument: &CoreTerm,
        expected: GlueCover<'b>,
    ) -> Result<PartialGlue<'b>, GlueError> {
        bounded(argument)?;
        let bound = self.bind_projection(target, self.index)?;
        verify_full(target, argument, bound.domain, &AxiomRegistry::new())?;
        self.replay(
            target,
            Image::Parameter(bound.name, argument),
            expected,
            CoreTerm::App(Heap::new(bound.function), Heap::new(argument.clone())),
        )
    }

    fn bind_projection(
        &self,
        target: &Context,
        expected: GlueCover<'_>,
    ) -> Result<BoundProjection<'_>, GlueError> {
        let ((name, ty), prefix) = self
            .ctx
            .term_bindings()
            .split_last()
            .ok_or(GlueError::ContextMismatch)?;
        if prefix.iter().any(|(n, _)| n == name) {
            return Err(GlueError::ContextMismatch);
        }
        bounded(ty)?;
        self.check_target(target, prefix, None, self.ctx.face_assumption())?;
        let projection = self.project(expected)?;
        // An application synthesizes its function's codomain. In particular,
        // synthesizing a bare pair loses a dependent Sigma's second type.
        // Express the checked result annotation in ordinary Pi syntax:
        // (lambda p : A(u). p) (project g). The argument is the independently
        // verified projection; a raw Glue value never enters this rule.
        let carrier = self.index.carrier;
        let result = crate::infer::fresh_term_name(self.ctx, "projection", &[carrier], &[]);
        let annotation = lam(&result, carrier, CoreTerm::Var(result.clone()));
        let body = CoreTerm::App(Heap::new(annotation), Heap::new(projection));
        let function = lam(name, ty, body);
        let goal = pi(name, ty, self.index.carrier.clone());
        verify_full(target, &function, &goal, &AxiomRegistry::new())?;
        Ok(BoundProjection {
            name: name.as_str(),
            domain: ty,
            function,
        })
    }

    fn check_target(
        &self,
        target: &Context,
        prefix: &[(Text, CoreTerm)],
        replaced: Option<&str>,
        assumption: &FaceFormula,
    ) -> Result<(), GlueError> {
        small(target.face_assumption())?;
        if target.face_assumption().is_bottom() {
            return Err(GlueError::EmptyContext);
        }
        for (_, ty) in prefix {
            bounded(ty)?;
        }
        if prefix != target.term_bindings()
            || self
                .ctx
                .dimension_names()
                .iter()
                .any(|n| replaced != Some(n.as_str()) && !target.dimension_names().contains(n))
            || !target.entails_face(assumption)?
        {
            return Err(GlueError::ContextMismatch);
        }

        Ok(())
    }

    fn replay<'b>(
        &self,
        target: &'b Context,
        image: Image<'_>,
        expected: GlueCover<'b>,
        projected: CoreTerm,
    ) -> Result<PartialGlue<'b>, GlueError> {
        if image.face(self.index.face)? != *expected.face
            || image.term(self.index.carrier)? != *expected.carrier
        {
            return Err(GlueError::IndexMismatch);
        }
        let mut points = List::new();
        for (wall, point) in self.index.walls.iter().zip(&self.points) {
            let face = image.face(wall.face)?;
            if target.assume_face(&face)?.face_assumption().is_bottom() {
                continue;
            }
            let new = expected
                .walls
                .get(points.len())
                .ok_or(GlueError::IndexMismatch)?;
            if face != *new.face
                || expected.carrier != new.carrier
                || image.term(wall.fiber)? != *new.fiber
                || image.term(wall.forward)? != *new.forward
                || image.term(wall.inverse)? != *new.inverse
            {
                return Err(GlueError::IndexMismatch);
            }
            points.push(image.term(point)?);
        }
        if points.len() != expected.walls.len() {
            return Err(GlueError::IndexMismatch);
        }
        let mut rebuilt = expected.introduce(target, &points, &image.term(&self.base)?)?;
        let projected_after = rebuilt.project(expected)?;
        // Formation of the path checks both endpoints in the image
        // carrier. Its reflexivity proof also checks their conversion.
        let (goal, proof) = agreement(target, expected.carrier, &projected, &projected_after)?;
        rebuilt.substitution = Some(Heap::new(GlueAgreement {
            projection: projected,
            goal,
            proof,
        }));
        Ok(rebuilt)
    }
}
