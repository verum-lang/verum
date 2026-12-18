//! Substitution of a single coordinate in an already checked system.
//! Terms and dimensions have disjoint name spaces. Rebuild the graph at
//! its new indices rather than transporting an untyped projection.

use super::{CLAUSES, GlueCover, GlueError, PartialGlue, bounded, small};
use crate::{AxiomRegistry, Context, CoreTerm, FaceFormula, IntervalExpr, substitute, verify_full};
use verum_common::{List, Text};

enum Image<'a> {
    Dimension(&'a str, &'a IntervalExpr),
    Parameter(&'a str, &'a CoreTerm, &'a CoreTerm),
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
            Self::Parameter(name, argument, _) => substitute(term, name, argument),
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
        self.replay(
            target,
            self.ctx.term_bindings(),
            Image::Dimension(dimension, replacement),
            expected,
        )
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
        let ((name, ty), prefix) = self
            .ctx
            .term_bindings()
            .split_last()
            .ok_or(GlueError::ContextMismatch)?;
        if prefix.iter().any(|(n, _)| n == name) {
            return Err(GlueError::ContextMismatch);
        }
        bounded(ty)?;
        bounded(argument)?;
        self.replay(
            target,
            prefix,
            Image::Parameter(name.as_str(), argument, ty),
            expected,
        )
    }

    fn replay<'b>(
        &self,
        target: &'b Context,
        prefix: &[(Text, CoreTerm)],
        image: Image<'_>,
        expected: GlueCover<'b>,
    ) -> Result<PartialGlue<'b>, GlueError> {
        small(target.face_assumption())?;
        if target.face_assumption().is_bottom() {
            return Err(GlueError::EmptyContext);
        }
        for (_, ty) in prefix {
            bounded(ty)?;
        }
        if prefix != target.term_bindings()
            || self.ctx.dimension_names().iter().any(|n| {
                !matches!(&image, Image::Dimension(d,_) if n.as_str()==*d)
                    && !target.dimension_names().contains(n)
            })
            || !target.entails_face(&image.face(self.ctx.face_assumption())?)?
        {
            return Err(GlueError::ContextMismatch);
        }

        if let Image::Parameter(_, argument, ty) = &image {
            verify_full(target, argument, ty, &AxiomRegistry::new())?;
        }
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
        expected.introduce(target, &points, &image.term(&self.base)?)
    }
}
