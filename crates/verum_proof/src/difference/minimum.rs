//! Check a packing lower bound and a negative-cycle upper bound together.
//! For each assignment satisfying the fixed background, any inconsistent
//! selection must hit a group falsified by that assignment. Pairwise disjoint
//! nonempty sets therefore require at least one distinct group per model.
//! This sufficient certificate need not exist for every true minimum.
use super::{Failure, Request, Role, Step, checked};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Scope<'a> {
    pub statement: Request<'a>,
    /// None exactly for fixed rows. Otherwise the index of the first row
    /// of this removable group. All its rows must have the same role.
    /// Enabled groups nominate the upper bound. Disabled groups remain
    /// eligible for competing selections and must be checked in every model.
    pub groups: &'a [Option<usize>],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Bound {
    Minimum { size: usize },
    Unknown { lower: usize, upper: usize },
}

/// Refusing a certificate does not refute the proposed minimum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Error {
    Replay(Failure),
    WrongGroups,
    InvalidGroup(usize),
    FalseBackground {
        model: usize,
        row: usize,
    },
    Overlap {
        first: usize,
        second: usize,
        group: usize,
    },
    NoEnabledViolation(usize),
}

impl From<Failure> for Error {
    fn from(failure: Failure) -> Self {
        Self::Replay(failure)
    }
}

/// Both bounds refer to the same independently approved source inventory
/// and grouping. No support sets or satisfiability flags come from the sender.
pub fn replay(
    approved: Scope<'_>,
    submitted: Scope<'_>,
    cycle: &[Step],
    models: &[&[i64]],
) -> Result<Bound, Error> {
    let statement = approved.statement;
    let groups = approved.groups;
    if groups.len() != statement.rows.len() || submitted.groups.len() != groups.len() {
        return Err(Error::WrongGroups);
    }
    // Charge every assignment and every row evaluation, including repeated
    // slices. Decode the formulas once. Each later edge test takes constant work.
    let per_model = statement
        .variables
        .len()
        .saturating_add(groups.len())
        .saturating_add(1);
    let cost = cycle
        .len()
        .saturating_add(groups.len())
        .saturating_add(models.len().saturating_mul(per_model));
    let input = checked(statement, submitted.statement, cost)?;
    if groups != submitted.groups {
        return Err(Error::WrongGroups);
    }
    let mut upper = 0;
    for (i, row) in input.rows.iter().enumerate() {
        match (row.role, groups[i]) {
            (Role::Fixed, None) => {}
            (Role::Enabled | Role::Disabled, Some(g))
                if g <= i && groups[g] == Some(g) && input.rows[g].role == row.role =>
            {
                if i == g && row.role == Role::Enabled {
                    upper += 1;
                }
            }
            _ => return Err(Error::InvalidGroup(i)),
        }
    }
    input.cycle(cycle)?;

    // One entry per possible group representative, never a model-by-row matrix.
    let mut owner: Box<[Option<usize>]> = (0..groups.len()).map(|_| None).collect();
    for (model, values) in models.iter().enumerate() {
        let mut hits_enabled = false;
        for row in input.violations(values)? {
            let group = groups[row].ok_or(Error::FalseBackground { model, row })?;
            hits_enabled |= input.rows[row].role == Role::Enabled;
            match owner[group] {
                Some(first) if first != model => {
                    return Err(Error::Overlap {
                        first,
                        second: model,
                        group,
                    });
                }
                _ => owner[group] = Some(model),
            }
        }
        if !hits_enabled {
            return Err(Error::NoEnabledViolation(model));
        }
    }
    // The cycle ensures every set hits an enabled group. Disjointness
    // means the number of accepted models cannot exceed the upper bound.
    let lower = models.len();
    if lower == upper {
        Ok(Bound::Minimum { size: upper })
    } else {
        Ok(Bound::Unknown { lower, upper })
    }
}
