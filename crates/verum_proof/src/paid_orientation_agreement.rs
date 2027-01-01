//! Agreement on the complete, externally registered signed ASCII roster.
//! Two lessons and one scene occupy distinct owner namespaces. A repeated
//! pivot of one rule is reported even when all copies share one source.
//! No program discovery, reply, delivery or payment enters the judgment.
use crate::paid_provenance::orientation;
pub use crate::paid_provenance::variable_interval::Agreement;

pub const PROFILE: &str = "verum-ascii-orientation-agreement/1";

#[derive(Clone, Copy)]
pub struct Plan<'a> {
    pub closed: bool,
    /// Ordered lesson owners followed by the scene owner.
    pub owners: [&'a str; 3],
    pub orientation: orientation::Plan<'a>,
}

#[derive(Clone, Copy)]
pub struct Evidence<'a> {
    pub closed: bool,
    pub pin: [u8; 32],
    pub orientation: orientation::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    Open,
    Owner(usize),
    Limit,
    Approval,
    Orientation(orientation::Failure),
}

#[derive(Debug, PartialEq, Eq)]
pub struct Checked {
    pub pin: [u8; 32],
    pub orientation: orientation::Checked,
    pub agreement: Agreement,
    /// Absolute path ordinals. The first scene path and the earliest path
    /// witnessing the reported disagreement. Different text takes priority.
    pub witness: Option<[usize; 2]>,
    /// First two different physical pivots of the first multi-hit program.
    /// Different programs sharing one source do not imply a repeated pivot.
    pub repeated_pivot: Option<[usize; 2]>,
}

impl Plan<'_> {
    fn bind(self) -> Result<([u8; 32], [u8; 32]), Failure> {
        if !self.closed {
            return Err(Failure::Open);
        }
        let mut h = blake3::Hasher::new_derive_key(PROFILE);
        for (i, owner) in self.owners.into_iter().enumerate() {
            if owner.len() > 1024 {
                return Err(Failure::Limit);
            }
            if owner.trim_ascii().is_empty()
                || !owner.is_ascii()
                || self.owners[..i].contains(&owner)
            {
                return Err(Failure::Owner(i));
            }
            h.update(&(owner.len() as u64).to_le_bytes());
            h.update(owner.as_bytes());
        }
        let inner = self.orientation.pin().map_err(Failure::Orientation)?;
        h.update(&inner);
        Ok((h.finalize().into(), inner))
    }

    /// Commitment only. Applicability is checked before receipt of the paths.
    pub fn pin(self) -> Result<[u8; 32], Failure> {
        self.bind().map(|(pin, _)| pin)
    }
}

pub struct Frozen<'a> {
    pin: [u8; 32],
    inner: [u8; 32],
    plan: orientation::Plan<'a>,
}

pub fn freeze<'a>(plan: Plan<'a>, approved: [u8; 32]) -> Result<Frozen<'a>, Failure> {
    let (pin, inner) = plan.bind()?;
    if pin != approved {
        return Err(Failure::Approval);
    }
    orientation::freeze(plan.orientation, inner).map_err(Failure::Orientation)?;
    Ok(Frozen {
        pin,
        inner,
        plan: plan.orientation,
    })
}

impl Frozen<'_> {
    pub fn verify(self, evidence: Evidence<'_>) -> Result<Checked, Failure> {
        if evidence.pin != self.pin {
            return Err(Failure::Approval);
        }
        if !evidence.closed {
            return Err(Failure::Open);
        }
        // No caller-supplied result can stand in for the full ordered replay.
        // Every scene path has a unique (program, pivot occurrence) and the
        // program's occurrences are contiguous. Values are ASCII lower-case
        // token vectors in physical order, even for negative directions.
        let verified = orientation::verify(self.plan, self.inner, evidence.orientation)
            .map_err(Failure::Orientation)?;
        let mut scene = evidence
            .orientation
            .paths
            .iter()
            .enumerate()
            .filter(|(_, p)| p.window == 2);
        let (base, first) = scene.next().ok_or(Failure::Open)?;
        let mut previous = (base, first.program);
        let mut repeated_pivot = None;
        let mut address = None;
        let mut text = None;
        for (i, path) in scene {
            if path.program == previous.1 {
                repeated_pivot.get_or_insert([previous.0, i]);
            }
            previous = (i, path.program);
            if path.value != first.value {
                text.get_or_insert([base, i]);
            } else if path.source != first.source {
                address.get_or_insert([base, i]);
            }
        }
        let agreement = match (text, address) {
            (Some(_), _) => Agreement::ConflictingText,
            (None, Some(_)) => Agreement::CompetingAddresses,
            (None, None) => Agreement::SingleAddress,
        };
        Ok(Checked {
            pin: self.pin,
            orientation: verified,
            agreement,
            witness: text.or(address),
            repeated_pivot,
        })
    }
}
