//! A second derivation from the supplied Event. The encoder consumes a
//! streaming merge and builds column tables. The reference sorts the whole
//! union, uses ranks in the two inputs and reads coordinates by original ID.
//! Neither path computes the decision or the compatibility predicate.
use crate::{
    Bounds, CELLS_PER_SEGMENT, Error, Event, MAX_SLOTS, Plan, Result, Slot, encode::Column,
    judgment::Goal,
};
use verum_common::{List, Maybe, Text};
use verum_source_proof::{SourceRequest, sha256};

pub(super) struct Reference<'a> {
    pub slots: List<Slot<'a>>,
    pub anchor: Maybe<usize>,
    pub observed: bool,
    pub decided: bool,
    pub field_only: bool,
    pub owner_offset: usize,
    pub columns: List<Column>,
    pub projected: usize,
}

fn width(event: &Event) -> usize {
    let Some(choice) = &event.decision else {
        return 0;
    };
    event
        .candidates
        .iter()
        .fold(choice.len(), |n, p| n.max(p.output.len()))
}

fn ranks<T>(xs: &[T], first: u64, last: u64, key: impl Fn(&T) -> u64) -> std::ops::Range<usize> {
    xs.partition_point(|p| key(p) < first)..xs.partition_point(|p| key(p) <= last)
}

fn row(event: &Event, id: Maybe<u64>) -> Slot<'_> {
    let output = id.and_then(|i| {
        let index = event.candidates.binary_search_by_key(&i, |p| p.id).ok()?;
        Some(event.candidates[index].output.as_slice())
    });
    Slot {
        id,
        output,
        retained: id.is_some_and(|i| event.retained.binary_search(&i).is_ok()),
    }
}

impl Plan<'_> {
    // The plan and its Event are immutable for the lifetime of any replay.
    // Check this once, before exposing the first request or inspecting evidence.
    pub(super) fn check_partition(&self) -> Result<()> {
        let event = self.event;
        let mut keys: List<_> = event
            .candidates
            .iter()
            .map(|p| p.id)
            .chain(event.retained.iter().copied())
            .collect();
        keys.sort_unstable();
        keys.dedup();
        let total = keys.len().max(1);
        let full = width(event);
        let columns = full
            + event
                .observation
                .as_ref()
                .map_or(0, |_| event.positions.len());
        let step = (CELLS_PER_SEGMENT / columns.max(1)).min(MAX_SLOTS);
        let anchor = event.retained.first().map_or(Ok(0), |id| {
            keys.binary_search(id).map_err(|_| Error::EvidenceMismatch)
        })?;
        if step == 0
            || self.full_width != full
            || self.anchor != anchor
            || self.slots.len() != total
            || self.segments.len() != total.div_ceil(step)
        {
            return Err(Error::EvidenceMismatch);
        }
        for (i, actual) in self.slots.iter().enumerate() {
            let expected = row(event, keys.get(i).copied());
            if actual.id != expected.id
                || actual.output != expected.output
                || actual.retained != expected.retained
            {
                return Err(Error::EvidenceMismatch);
            }
        }
        for (ordinal, b) in self.segments.iter().enumerate() {
            let start = ordinal * step;
            let end = total.min(start + step);
            let first_id = keys.get(start).copied();
            let last_id = keys.get(end - 1).copied();
            let (candidates, retained) = match (first_id, last_id) {
                (Some(lo), Some(hi)) => (
                    ranks(event.candidates.as_slice(), lo, hi, |p| p.id),
                    ranks(event.retained.as_slice(), lo, hi, |i| *i),
                ),
                (None, None) if keys.is_empty() => (0..0, 0..0),
                _ => return Err(Error::EvidenceMismatch),
            };
            let expected = Bounds {
                ordinal,
                slots: start..end,
                candidates,
                retained,
                first_id,
                last_id,
            };
            if *b != expected {
                return Err(Error::EvidenceMismatch);
            }
        }
        Ok(())
    }

    // Build a new table from the input ranges. The original request supplies
    // byte offsets and a hash for the nominal types, never cell contents.
    pub(super) fn reference_goal(
        &self,
        index: usize,
        request: &SourceRequest,
        counterexample: Maybe<usize>,
    ) -> Result<Goal> {
        let b = self.segments.get(index).ok_or(Error::EvidenceMismatch)?;
        let event = self.event;
        let mut ids: List<_> = event.candidates.as_slice()[b.candidates.clone()]
            .iter()
            .map(|p| p.id)
            .chain(
                event.retained.as_slice()[b.retained.clone()]
                    .iter()
                    .copied(),
            )
            .collect();
        ids.sort_unstable();
        ids.dedup();
        let mut slots: List<_> = ids.iter().map(|&id| row(event, Some(id))).collect();
        if ids.is_empty() && event.candidates.is_empty() && event.retained.is_empty() {
            slots.push(row(event, None));
        }
        if slots.len() != b.slots.len() {
            return Err(Error::EvidenceMismatch);
        }
        let anchor = match event.retained.first() {
            Some(id) => ids.binary_search(id).ok(),
            None => (index == 0).then_some(0),
        };
        let offset = |prefix: &str| {
            request
                .source
                .find(prefix)
                .map(|i| i + 1)
                .ok_or(Error::EvidenceMismatch)
        };
        let mut columns = List::new();
        let mut add = |index: Maybe<usize>, target: &[u64]| -> Result<()> {
            let read = |xs: &[u64]| index.and_then(|i| xs.get(i).copied());
            let values: List<_> = slots.iter().map(|s| s.output.and_then(read)).collect();
            let target = read(target);
            let mut atoms: List<_> = [None, Some(0), target]
                .into_iter()
                .chain(values.iter().copied())
                .collect();
            atoms.sort_unstable();
            atoms.dedup();
            let name: Text = format!("Cell{}", columns.len()).into();
            columns.push(Column {
                offset: offset(&format!("\ntype {name} is "))?,
                name,
                atoms,
                target,
                values,
            });
            Ok(())
        };
        if let Some(xs) = &event.observation {
            for &position in &event.positions {
                add(usize::try_from(position).ok(), xs.as_slice())?;
            }
        }
        if let Some(xs) = &event.decision {
            for i in 0..self.full_width {
                add(Some(i), xs.as_slice())?;
            }
        }
        let reference = Reference {
            slots,
            anchor,
            observed: event.observation.is_some(),
            decided: event.decision.is_some(),
            field_only: event.field_only,
            owner_offset: offset("\ntype Owner is ")?,
            columns,
            projected: event
                .observation
                .as_ref()
                .map_or(0, |_| event.positions.len()),
        };
        reference.goal(&sha256(request.source.as_bytes()), counterexample)
    }
}
