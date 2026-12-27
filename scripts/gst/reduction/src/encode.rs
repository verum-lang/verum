//! Encode projections, never a host evaluation of compatibility. Atom labels
//! become constructors. Only the selected constructor's arm returns true.
use crate::{Error, Plan, Result, SCHEMA, Slot};
use std::fmt::Write;
use verum_common::{List, Maybe, Text};
use verum_source_proof::{SourceRequest, finite};

pub(super) const DECLARATION: &str = "valid";

pub(super) struct Column {
    pub offset: usize,
    pub name: Text,
    pub atoms: List<Maybe<u64>>,
    pub target: Maybe<u64>,
    pub values: List<Maybe<u64>>,
}

fn coordinate(output: &[u64], index: u64) -> Maybe<u64> {
    output.get(usize::try_from(index).ok()?).copied()
}

fn tag(atom: Maybe<u64>) -> Text {
    atom.map_or_else(|| "Gap".into(), |a| format!("T{a}").into())
}

pub(super) struct Block<'a> {
    pub slots: &'a [Slot<'a>],
    pub owner_offset: usize,
    pub columns: List<Column>,
    pub function_offset: usize,
    pub request: SourceRequest,
}

fn table(out: &mut Text, len: usize, value: impl Fn(usize) -> Text) {
    out.push_str("match s { ");
    for i in 0..len {
        write!(out, "Owner.S{i} => {}, ", value(i)).unwrap();
    }
    out.push('}');
}

fn comparisons(out: &mut Text, columns: &[Column]) {
    if columns.is_empty() {
        out.push_str("true");
    }
    for (i, col) in columns.iter().enumerate() {
        if i > 0 {
            out.push_str(" && ");
        }
        out.push_str("(match (");
        table(out, col.values.len(), |s| {
            format!("{}.{}", col.name, tag(col.values[s])).into()
        });
        write!(
            out,
            ") {{ {}.{} => true, _ => false }})",
            col.name,
            tag(col.target)
        )
        .unwrap();
    }
}

impl Plan<'_> {
    pub(super) fn block(&self, index: usize) -> Result<Block<'_>> {
        let b = self.segments.get(index).ok_or(Error::EvidenceMismatch)?;
        let slots = &self.slots.as_slice()[b.slots.clone()];
        let anchor = b
            .slots
            .contains(&self.anchor)
            .then(|| self.anchor - b.slots.start);
        let mut out = Text::new();
        writeln!(
            out,
            "// {SCHEMA} {} #{index} slots {:?} candidates {:?} retained {:?}",
            self.digest, b.slots, b.candidates, b.retained
        )
        .unwrap();
        if let Some(hash) = &self.case_sha256 {
            writeln!(out, "// case {hash}").unwrap();
        }
        out.push_str("// IDs");
        for slot in slots {
            write!(out, " {:?}", slot.id).unwrap();
        }
        out.push('\n');
        let owner_offset = out.len();
        out.push_str("type Owner is S0");
        for i in 1..slots.len() {
            write!(out, " | S{i}").unwrap();
        }
        out.push_str(";\n");

        let mut columns = List::new();
        let mut column = |position: u64, output: &[u64]| {
            let target = coordinate(output, position);
            let values: List<_> = slots
                .iter()
                .map(|s| s.output.and_then(|xs| coordinate(xs, position)))
                .collect();
            let mut atoms = values.clone();
            atoms.push(target);
            // Ensure that the wildcard always covers at least one branch.
            atoms.push(None);
            atoms.push(Some(0));
            atoms.sort_unstable();
            atoms.dedup();
            let name: Text = format!("Cell{}", columns.len()).into();
            let offset = out.len();
            write!(out, "type {name} is Gap").unwrap();
            for &atom in atoms.iter().skip(1) {
                write!(out, " | {}", tag(atom)).unwrap();
            }
            out.push_str(";\n");
            columns.push(Column {
                offset,
                name,
                atoms,
                target,
                values,
            });
        };
        let event = self.event;
        let observed = event.observation.is_some();
        let decided = event.decision.is_some();
        let field_only = event.field_only;
        let projected = if let Some(obs) = &event.observation {
            for &position in &event.positions {
                column(position, obs.as_slice());
            }
            event.positions.len()
        } else {
            0
        };
        if let Some(choice) = &event.decision {
            for position in 0..self.full_width {
                column(position as u64, choice.as_slice());
            }
        }

        let function_offset = out.len();
        out.push_str("fn valid(s:Owner)->Bool ensures result {\n    let present = ");
        table(&mut out, slots.len(), |i| {
            slots[i].output.is_some().to_string().into()
        });
        out.push_str(";\n    let kept = ");
        table(&mut out, slots.len(), |i| {
            slots[i].retained.to_string().into()
        });
        out.push_str(";\n    let required = ");
        table(&mut out, slots.len(), |i| {
            (Some(i) == anchor).to_string().into()
        });
        out.push_str(";\n    let agrees = ");
        comparisons(&mut out, &columns.as_slice()[..projected]);
        out.push_str(";\n    let full = ");
        comparisons(&mut out, &columns.as_slice()[projected..]);
        writeln!(
            out,
            ";\n    let survives = present && (!{observed} || agrees);"
        )
        .unwrap();
        write!(out,"    (kept == survives) && (!{decided} || ({observed} && !{field_only} && (!required || survives) && (!survives || full)))\n}}").unwrap();
        Ok(Block {
            slots,
            owner_offset,
            columns,
            function_offset,
            request: SourceRequest {
                profile: finite::PROFILE.into(),
                declaration: DECLARATION.into(),
                source: out.into(),
            },
        })
    }

    /// The exact finite contract, including the canonical event and slot binding.
    pub fn request(&self, index: usize) -> Result<SourceRequest> {
        self.block(index).map(|b| b.request)
    }
}
