//! Shared bounded input for both lesson checkers. No program execution here.
use super::{
    credit_wire::{Name, Reject, Result, Rows, frame, hash},
    wire::Object,
};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{ffi::OsStr, io::Read};
use verum_proof::{paid_provenance::renaming as model, paid_suffix as core};

pub(super) fn checker(domain: &str, extra: &[&str]) -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key(domain);
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        include_str!("mod.rs"),
        include_str!("../../src/paid_provenance/renaming.rs"),
        include_str!("../../src/paid_provenance.rs"),
        include_str!("../../src/paid_domain.rs"),
        include_str!("../credit_wire/mod.rs"),
        include_str!("../graph_replay/wire.rs"),
    ]
    .into_iter()
    .chain(extra.iter().copied())
    {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    h.finalize()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Span {
    start: usize,
    end: usize,
}

impl Span {
    pub(super) fn range(&self) -> core::Span {
        core::Span {
            start: self.start,
            end: self.end,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Lesson {
    owner: Name,
    text: Name,
    mask: Rows<usize, 128>,
}
impl Lesson {
    fn claim(&self) -> Result<model::Lesson<'_>> {
        Ok(model::Lesson {
            owner: &self.owner,
            text: &self.text,
            mask: self.mask.get()?,
        })
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Program {
    id: Name,
    rule_json: Name,
}
#[derive(Deserialize)]
#[serde(untagged)]
pub(super) enum Atom {
    L(Name),
    V(usize),
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
pub(super) enum Record {
    Row {
        window: usize,
        row: usize,
        event: Object<Span>,
    },
    Contact {
        slot: usize,
        query: Object<Span>,
        anchor: Object<Span>,
    },
    Copy {
        program: Name,
        slot: usize,
        query: Object<Span>,
        anchor: Object<Span>,
        source: Object<Span>,
        value: Name,
    },
}
pub(super) type Records = Rows<Object<Record>, 4096>;
pub(super) fn decode_records(r: &Records) -> Result<Box<[model::Record<'_>]>> {
    Ok(r.get()?
        .iter()
        .map(|Object(x)| match x {
            Record::Row { window, row, event } => model::Record::Row {
                window: *window,
                row: *row,
                event: event.0.range(),
            },
            Record::Contact {
                slot,
                query,
                anchor,
            } => model::Record::Contact {
                slot: *slot,
                query: query.0.range(),
                anchor: anchor.0.range(),
            },
            Record::Copy {
                program,
                slot,
                query,
                anchor,
                source,
                value,
            } => model::Record::Copy {
                program,
                slot: *slot,
                query: query.0.range(),
                anchor: anchor.0.range(),
                source: source.0.range(),
                value,
            },
        })
        .collect())
}
pub(super) fn decode<T: DeserializeOwned>(
    input: impl Read,
    digest: &mut Value,
    expected: Option<&str>,
) -> Result<T> {
    let mut actual = None;
    let bytes = frame(input, &mut actual)?;
    *digest = json!(actual);
    if expected.is_some() && actual.as_deref() != expected {
        return Err(Reject::ApprovalMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|o| o.0)
        .map_err(|_| Reject::Malformed)
}

pub(super) fn check_identity(profile: &str, checker: &str, reply: &Value) -> Result<()> {
    if reply["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if reply["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

pub(super) fn span(s: core::Span) -> Value {
    json!({"start":s.start,"end":s.end})
}
pub(super) fn refuse(out: &mut Value, e: model::Failure) {
    use model::Failure::*;
    out["reason"] = json!(match e {
        Limit => "resource_exhausted",
        Unsupported => "unsupported",
        Approval => "root_mismatch",
        Open => "open",
        Roster => "invalid_roster",
        NoReduction => "no_reduction",
        Pattern(_) => "pattern_mismatch",
        Equality(_) => "equality_mismatch",
        Mask(_) => "mask_mismatch",
        Split(_) => "split_contacts",
        AmbiguousLesson(_) => "ambiguous_lesson",
        LessonMismatch(_) => "lesson_mismatch",
        Uncovered { .. } => "uncovered",
        Missing(_) => "missing_record",
        Extra(_) => "extra_record",
        Mismatch(_) => "record_mismatch",
        CompetingAddresses(_) => "competing_addresses",
        ConflictingText(_) => "conflicting_text",
        UnverifiedContact { .. } => "unverified_contact",
        ControlMismatch => "control_mismatch",
    });
    match e {
        Pattern(i) | Equality(i) => out["slot"] = json!(i),
        Mask(i)
        | Split(i)
        | AmbiguousLesson(i)
        | LessonMismatch(i)
        | CompetingAddresses(i)
        | ConflictingText(i) => out["window"] = json!(i),
        Missing(i) | Extra(i) | Mismatch(i) => out["record"] = json!(i),
        Uncovered { window, program } => {
            out["window"] = json!(window);
            out["program"] = json!(program);
        }
        UnverifiedContact {
            window,
            row,
            omitted,
            seeds,
            query,
            anchor,
            source,
        } => {
            out["challenge"] = json!({"window":window,"row":row,"omitted":span(omitted),"seeds":seeds.map(span),
        "query":span(query),"anchor":span(anchor),"source":span(source)});
        }
        _ => {}
    }
}
pub(super) fn pin(s: &OsStr) -> Result<&str> {
    let t = s.to_str().ok_or(Reject::Malformed)?;
    hash(t)?;
    Ok(t)
}

pub(super) type Lessons = [Object<Lesson>; 2];
pub(super) type Slots = Rows<usize, 128>;
pub(super) type Pattern = Rows<Atom, 128>;
pub(super) type Programs = Rows<Object<Program>, 128>;

// Keep the owned arrays alive for the complete borrowed Pair and Frozen.
pub(super) struct Inputs<'a> {
    lessons: [model::Lesson<'a>; 2],
    slots: &'a [usize],
    pattern: Box<[model::Atom<'a>]>,
    programs: Box<[model::Program<'a>]>,
}

impl Inputs<'_> {
    pub fn pair(&self) -> model::Pair<'_> {
        model::Pair {
            lessons: self.lessons,
            slots: self.slots,
            pattern: &self.pattern,
            programs: &self.programs,
        }
    }
}

pub(super) fn inputs<'a>(
    lessons: &'a Lessons,
    slots: &'a Slots,
    pattern: &'a Pattern,
    programs: &'a Programs,
) -> Result<Inputs<'a>> {
    let pattern = pattern
        .get()?
        .iter()
        .map(|x| match x {
            Atom::L(s) => model::Atom::Literal(s),
            Atom::V(i) => model::Atom::Variable(*i),
        })
        .collect::<Box<[_]>>();
    let programs = programs
        .get()?
        .iter()
        .map(|Object(p)| model::Program {
            id: &p.id,
            rule_json: &p.rule_json,
        })
        .collect::<Box<[_]>>();

    Ok(Inputs {
        lessons: [lessons[0].0.claim()?, lessons[1].0.claim()?],
        slots: slots.get()?,
        pattern,
        programs,
    })
}
