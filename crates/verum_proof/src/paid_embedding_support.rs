//! Resolve one support mask across a closed, independently registered lesson
//! inventory. Uniqueness here is about ordered absolute slots. Different pairs
//! and programs can support the same slots. No facts or replies are inferred.
use crate::{
    paid_embedding_anchor as anchor, paid_embedding_equal as equal,
    paid_embedding_extension as ext,
    paid_embedding_slots::Submission,
    paid_embedding_stable as stable,
    paid_provenance::renaming::{self as model, Atom, Pair},
};

/// Trusted receiver input. Pin all equal::pin(pair.pin()?) values in order
/// and the intended pair/program before the new scene. Then approve the
/// anchor pin, which binds the extension, masks, selected slots and pivot.
#[derive(Clone, Copy)]
pub struct Approval<'a> {
    pub closed: bool,
    pub lesson_pins: &'a [[u8; 32]],
    pub pair: usize,
    pub program: usize,
    pub anchor_pin: [u8; 32],
}

#[derive(Clone, Copy)]
pub struct Lessons<'a> {
    pub pair: Pair<'a>,
    pub proof: equal::Evidence<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Open,
    Limit,
    Count,
    Approval,
    Lessons(usize, equal::Error),
    Extension(ext::Error),
    Anchor(anchor::Error),
    UnsupportedChoice,
    Ambiguous { first: usize, second: usize },
    Slots,
    Pivot,
}

/// A preflight token only. The proposed image still needs both extrema.
pub struct Frozen<'a> {
    pin: [u8; 32],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
}

// Only the rule consumer needs the selected lesson token. Its borrows
// depend on the lessons, not on the lifetime of the proposed extension.
pub(crate) struct Selected<'a> {
    pub lessons: model::Frozen<'a>,
    pub rule_budget: Option<usize>,
}

// Only the receiving API selects a policy, never a submitted pair, path
// or answer. /1 trusts its typed Approval directly. /2 authenticates the
// submitted registry and the joint goal against two external pins.
enum Expected {
    Changed {
        anchor: [u8; 32],
    },
    Stable {
        registered: [u8; 32],
        approved: [u8; 32],
    },
}

fn fits(pair: Pair<'_>, x: ext::Approval<'_>, expected: &Expected) -> bool {
    let [small, large] = x.slot.masks;
    pair.pattern.len() == x.pattern.len()
        && pair
            .pattern
            .iter()
            .zip(x.pattern)
            .enumerate()
            .all(|(i, (&a, &b))| match (a, b) {
                (Atom::Literal(l), Atom::Literal(r)) => l.eq_ignore_ascii_case(r),
                (Atom::Variable(l), Atom::Variable(r)) => l == i && r == i,
                (Atom::Variable(k), Atom::Literal(_)) => {
                    k == i && matches!(expected, Expected::Stable { .. })
                }
                _ => false,
            })
        && pair
            .slots
            .iter()
            .all(|&i| small.contains(&i) && x.embedding.get(i).is_some_and(|j| large.contains(j)))
}

/// Only prior lesson proofs enter this phase. Check even unrelated and
/// trailing entries before reporting an ambiguity. Never select a mask by
/// the new path evidence, a preferred pivot, or the result of a prediction.
pub fn freeze<'a>(
    approved: Approval<'_>,
    entries: &[Lessons<'_>],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
) -> Result<Frozen<'a>, Error> {
    preflight(
        Expected::Changed {
            anchor: approved.anchor_pin,
        },
        stable::Registry {
            closed: approved.closed,
            lesson_pins: approved.lesson_pins,
            pair: approved.pair,
            program: approved.program,
        },
        entries,
        selection,
        extension,
    )
    .map(|(frozen, _)| frozen)
}

// No crate-wide entry point accepts a caller-selected policy plus an
// unverified registry. Only freeze() above owns the trusted /1 roster.
pub(crate) fn stable_preflight<'a, 'l>(
    registered: [u8; 32],
    approved: [u8; 32],
    registry: stable::Registry<'_>,
    entries: &[Lessons<'l>],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
) -> Result<(Frozen<'a>, Selected<'l>), Error> {
    preflight(
        Expected::Stable {
            registered,
            approved,
        },
        registry,
        entries,
        selection,
        extension,
    )
}

fn preflight<'a, 'l>(
    expected: Expected,
    registry: stable::Registry<'_>,
    entries: &[Lessons<'l>],
    selection: anchor::Approval<'a>,
    extension: ext::Approval<'a>,
) -> Result<(Frozen<'a>, Selected<'l>), Error> {
    match expected {
        Expected::Changed { .. } => registry.validate()?,
        Expected::Stable { registered, .. } => {
            if registry.pin()? != registered {
                return Err(Error::Approval);
            }
        }
    }
    if entries.len() > 128 {
        return Err(Error::Limit);
    }
    if entries.len() != registry.lesson_pins.len() {
        return Err(Error::Count);
    }
    let anchor_pin = selection.pin().map_err(Error::Anchor)?;
    let accepted = match expected {
        Expected::Changed { anchor } => anchor_pin == anchor,
        Expected::Stable {
            registered,
            approved,
        } => stable::pin(registered, anchor_pin) == approved,
    };
    if !accepted || extension.pin().map_err(Error::Extension)? != selection.extension_pin {
        return Err(Error::Approval);
    }
    let mut remaining = crate::admission::MAX_NODES;
    let mut selected = None;
    for (i, (&pin, entry)) in registry.lesson_pins.iter().zip(entries).enumerate() {
        remaining = remaining
            .checked_sub(entry.proof.lessons.records.len())
            .ok_or(Error::Limit)?;
        let token = equal::verify(pin, entry.pair, entry.proof).map_err(|e| Error::Lessons(i, e))?;
        if i == registry.pair {
            selected = Some(token);
        }
    }
    let mut applicable = entries
        .iter()
        .enumerate()
        .filter(|(_, entry)| fits(entry.pair, extension, &expected));
    let (first, seed) = applicable.next().ok_or(Error::UnsupportedChoice)?;
    let mut chosen = (first == registry.pair).then_some(seed);
    for (second, entry) in applicable {
        if entry.pair.slots != seed.pair.slots {
            return Err(Error::Ambiguous { first, second });
        }
        if second == registry.pair {
            chosen = Some(entry);
        }
    }
    let chosen = chosen.ok_or(Error::UnsupportedChoice)?;
    if selection.slots != chosen.pair.slots {
        return Err(Error::Slots);
    }
    let pivot = chosen
        .proof
        .pivots
        .get(registry.program)
        .ok_or(Error::UnsupportedChoice)?;
    if selection.pivot != pivot.rank {
        return Err(Error::Pivot);
    }
    // Keep all structural contenders through the ambiguity check. Equal
    // verified both question partitions. Repetitions involving a variable
    // in the lessons must be variables at every occurrence, since literals
    // never change. For retained values in /2 check even later literals.
    let question = chosen.pair.lessons[0].text;
    let word = |image: &crate::paid_embedding::Image| &question[image.left.start..image.left.end];
    for (i, image) in chosen.proof.words.iter().enumerate() {
        if !matches!(chosen.pair.pattern[i], Atom::Variable(_)) {
            continue;
        }
        if chosen.proof.words[..i]
            .iter()
            .any(|prev| word(prev).eq_ignore_ascii_case(word(image)))
        {
            return Err(Error::UnsupportedChoice);
        }
        // fits permits this combination only for the stable profile.
        if let Atom::Literal(value) = extension.pattern[i]
            && extension.pattern.iter().enumerate().any(|(j, other)| {
                j != i && matches!(other, Atom::Literal(b) if value.eq_ignore_ascii_case(b))
            })
        {
            return Err(Error::UnsupportedChoice);
        }
    }
    Ok((
        Frozen {
            pin: anchor_pin,
            selection,
            extension,
        },
        Selected {
            lessons: selected.ok_or(Error::UnsupportedChoice)?,
            // Keep the existing rule-only charge and error priority. Other
            // consumers impose no additional bound on the selected pair.
            rule_budget: remaining.checked_sub(chosen.proof.lessons.records.len()),
        },
    ))
}

impl Frozen<'_> {
    /// Reuse the full relation, extension and physical binding checks.
    /// Facts, joint coverage and program execution remain separate.
    pub fn verify(
        self,
        item: Submission<'_>,
        evidence: anchor::Evidence<'_>,
    ) -> Result<anchor::Checked, anchor::Error> {
        anchor::verify(self.pin, self.selection, self.extension, item, evidence)
    }
}
