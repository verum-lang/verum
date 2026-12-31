//! A finite necessary condition for issuing a probe, before the one-loss replay.
//! The reviewer supplies one complete ordered set of mandatory readers, a
//! common parse and coordinate system, and the projection of every fine key.
//! These tables are bound to the strategy's source scope, revision and session.
//! Sound extraction, common physical intervals and actual replies are external.
//! A surviving key alone never establishes availability. All errors leave the
//! composed judgment unknown, including a rejected attempt to pay for a loss.

use crate::{
    admission::{MAX_BYTES, MAX_NODES},
    one_loss,
};

const WIDTH: usize = u128::BITS as usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Key<'a> {
    pub form: &'a str,
    pub slot: u64,
    pub context: &'a str,
    /// Index of the fixed frame under the one approved projection.
    pub frame: Option<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Fine,
    Fixed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reader<'a> {
    pub id: &'a str,
    pub kind: Kind,
    /// One mask per approved probe in order. Fine bits index keys and
    /// fixed bits index frames. None is unreported, Some(0) is known empty.
    pub menus: &'a [Option<u128>],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Inventory<'a> {
    pub keys: &'a [Key<'a>],
    pub frames: &'a [&'a str],
    pub readers: &'a [Reader<'a>],
}

#[derive(Clone, Copy)]
pub enum Goal<'a> {
    /// Approve both fields together before accepting evidence. Closure
    /// covers the full ordered roster, every probe and every possible fine
    /// key, including for a roster consisting solely of fixed readers.
    Closed {
        table: one_loss::Input<'a>,
        inventory: Inventory<'a>,
    },
    Open,
    Universal,
}

pub struct Evidence<'a> {
    pub inventory: Inventory<'a>,
    pub strategy: one_loss::Evidence<'a>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Support {
    /// All surviving fine keys, in the approved key space.
    NotExcluded { keys: u128 },
    /// Zero-based reader at which the cumulative intersection first emptied.
    Disjoint { first_empty: usize },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Failure {
    Open,
    /// No approved fine-key universe was supplied, even for fixed readers.
    MissingFineKeys,
    /// The approved key at this ordinal lacks its image in the frame table.
    MissingProjection {
        key: usize,
    },
    Unsupported,
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    Incompatible {
        node: usize,
        probe: usize,
        first_empty: usize,
    },
    Strategy(one_loss::Failure),
}

#[derive(Debug)]
pub struct Checked<'a> {
    inventory: Inventory<'a>,
    support: Box<[Support]>,
    strategy: one_loss::Checked<'a>,
}

impl<'a> Checked<'a> {
    pub fn inventory(&self) -> Inventory<'a> {
        self.inventory
    }

    pub fn support(&self) -> &[Support] {
        &self.support
    }

    pub fn strategy(&self) -> &one_loss::Checked<'a> {
        &self.strategy
    }
}

fn debit(left: &mut usize, units: usize) -> Result<(), Failure> {
    *left = left.checked_sub(units).ok_or(Failure::ResourceExhausted)?;
    Ok(())
}

fn label(bytes: &mut usize, text: &str) -> Result<(), Failure> {
    if text.is_empty() {
        return Err(Failure::InvalidScope);
    }
    debit(bytes, text.len())
}

fn closed<'a>(goal: Goal<'a>) -> Result<(one_loss::Input<'a>, Inventory<'a>), Failure> {
    match goal {
        Goal::Closed { table, inventory } => Ok((table, inventory)),
        Goal::Open => Err(Failure::Open),
        Goal::Universal => Err(Failure::Unsupported),
    }
}

/// Compute the menu filter for every candidate before a tree is supplied.
/// Validates the frame inventory only. Prices, forecasts and availability
/// remain obligations of one_loss::replay.
pub fn support(goal: Goal<'_>) -> Result<Box<[Support]>, Failure> {
    let (
        table,
        Inventory {
            keys,
            frames,
            readers,
        },
    ) = closed(goal)?;
    let n = table.probes.len();
    if [keys.len(), frames.len(), readers.len(), n]
        .into_iter()
        .any(|size| size > WIDTH)
    {
        return Err(Failure::ResourceExhausted);
    }
    // A frame need not have a preimage. Its identifier never supplies
    // a fine key, even for one frame and one mandatory fixed reader.
    if keys.is_empty() {
        return Err(Failure::MissingFineKeys);
    }
    if frames.is_empty() || readers.is_empty() {
        return Err(Failure::Open);
    }

    let mut bytes = MAX_BYTES;
    let mut work = MAX_NODES;
    for (i, &frame) in frames.iter().enumerate() {
        label(&mut bytes, frame)?;
        if frames[..i].contains(&frame) {
            return Err(Failure::InvalidScope);
        }
    }
    // Preimages use the full fine key space. Projection is single-valued,
    // and different fine keys may collapse to the same frame.
    let mut preimage = [0u128; WIDTH];
    for (i, key) in keys.iter().enumerate() {
        label(&mut bytes, key.form)?;
        label(&mut bytes, key.context)?;
        let frame = key.frame.ok_or(Failure::MissingProjection { key: i })?;
        if frame >= frames.len()
            || keys[..i]
                .iter()
                .any(|k| (k.form, k.slot, k.context) == (key.form, key.slot, key.context))
        {
            return Err(Failure::InvalidScope);
        }
        preimage[frame] |= 1 << i;
    }
    let all_keys = u128::MAX >> (WIDTH - keys.len());
    let all_frames = u128::MAX >> (WIDTH - frames.len());
    let mut result: Box<[_]> = (0..n)
        .map(|_| Support::NotExcluded { keys: all_keys })
        .collect();
    for (i, reader) in readers.iter().enumerate() {
        label(&mut bytes, reader.id)?;
        if readers[..i].iter().any(|r| r.id == reader.id) {
            return Err(Failure::InvalidScope);
        }
        if reader.menus.len() != n {
            return Err(Failure::Open);
        }
        debit(&mut work, n)?;
        for (cell, &menu) in result.iter_mut().zip(reader.menus) {
            // Check every row even after finding an empty prefix.
            let mut mask = menu.ok_or(Failure::Open)?;
            let allowed = match reader.kind {
                Kind::Fine if mask & !all_keys == 0 => mask,
                Kind::Fixed if mask & !all_frames == 0 => {
                    debit(&mut work, mask.count_ones() as usize)?;
                    let mut fine = 0;
                    while mask != 0 {
                        fine |= preimage[mask.trailing_zeros() as usize];
                        mask &= mask - 1;
                    }
                    fine
                }
                _ => return Err(Failure::InvalidScope),
            };
            if let Support::NotExcluded { keys } = cell {
                *keys &= allowed;
                if *keys == 0 {
                    *cell = Support::Disjoint { first_empty: i };
                }
            }
        }
    }
    Ok(result)
}

/// A disjoint probe is never issued, even on a paid loss continuation.
/// Unused disjoint probes leave the original table and budget untouched.
pub fn replay<'a>(goal: Goal<'a>, offered: &Evidence<'a>) -> Result<Checked<'a>, Failure> {
    let (table, inventory) = closed(goal)?;
    let support = support(goal)?;
    if inventory != offered.inventory {
        return Err(Failure::InputMismatch);
    }
    if offered.strategy.nodes.len() > MAX_NODES {
        return Err(Failure::ResourceExhausted);
    }
    for (node, step) in offered.strategy.nodes.iter().enumerate() {
        if let one_loss::Node::Ask { probe, .. } = *step
            && let Some(&Support::Disjoint { first_empty }) = support.get(probe)
        {
            return Err(Failure::Incompatible {
                node,
                probe,
                first_empty,
            });
        }
    }
    let strategy = one_loss::replay(one_loss::Goal::Closed(table), &offered.strategy)
        .map_err(Failure::Strategy)?;
    Ok(Checked {
        inventory,
        support,
        strategy,
    })
}
