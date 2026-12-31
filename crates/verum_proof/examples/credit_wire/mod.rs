//! Shared bounded frame and total, state-major table decoder.
//! Both profiles supply their own goal and distinct evidence types.
use serde::{
    Deserialize, Deserializer, Serialize,
    de::{IgnoredAny, SeqAccess, Visitor},
};
use std::{fmt, io::Read, marker::PhantomData};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    transition_table::{Answer, Cell, Input, Table, Transition},
};

#[derive(Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Reject {
    Io,
    Malformed,
    ApprovalMismatch,
    ProfileMismatch,
    CheckerMismatch,
    Incomplete,
    ResourceExhausted,
    Unsupported,
    InvalidScope,
    InputMismatch,
    ArithmeticRange,
    InvalidProof,
    NoInitialStep,
}
pub(super) type Result<T> = std::result::Result<T, Reject>;

// Limits are checked before interpretation. Excess elements are drained so
// malformed trailing syntax cannot silently complete a shorter request.
pub(super) struct Rows<T, const N: usize = MAX_NODES>(Vec<T>, bool);
impl<T, const N: usize> Rows<T, N> {
    pub(super) fn get(&self) -> Result<&[T]> {
        if self.1 {
            Err(Reject::ResourceExhausted)
        } else {
            Ok(&self.0)
        }
    }
}
impl<'de, T: Deserialize<'de>, const N: usize> Deserialize<'de> for Rows<T, N> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Seq<T, const N: usize>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>, const N: usize> Visitor<'de> for Seq<T, N> {
            type Value = Rows<T, N>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("array")
            }
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut rows = Vec::new();
                while let Some(row) = seq.next_element()? {
                    if rows.len() == N {
                        while seq.next_element::<IgnoredAny>()?.is_some() {}
                        return Ok(Rows(rows, true));
                    }
                    rows.push(row);
                }
                Ok(Rows(rows, false))
            }
        }
        d.deserialize_seq(Seq::<T, N>(PhantomData))
    }
}

pub(super) type Name = Box<str>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Machine {
    owner: Name,
    session: Name,
    unit: Name,
    pub(super) initial: u16,
    cells: Rows<Option<(u16, u64, u16)>>,
}

pub(super) fn hash(value: &str) -> Result<[u8; 32]> {
    if value.len() != 64
        || !value
            .bytes()
            .all(|x| x.is_ascii_digit() || matches!(x, b'a'..=b'f'))
    {
        return Err(Reject::Malformed);
    }
    let mut data = [0; 32];
    for (i, v) in data.iter_mut().enumerate() {
        *v = u8::from_str_radix(&value[2 * i..2 * i + 2], 16).map_err(|_| Reject::Malformed)?;
    }
    Ok(data)
}

fn index<T: Copy>(rows: &[T], n: u16) -> Result<T> {
    rows.get(usize::from(n))
        .copied()
        .ok_or(Reject::InvalidScope)
}

impl Machine {
    pub(super) fn check_size(&self, states: usize, inputs: usize) -> Result<()> {
        if states == 0 || inputs == 0 {
            return Err(Reject::InvalidScope);
        }
        let cells = states
            .checked_mul(inputs)
            .filter(|&n| n <= MAX_NODES)
            .ok_or(Reject::ResourceExhausted)?;
        if self.cells.get()?.len() != cells {
            return Err(Reject::Incomplete);
        }
        Ok(())
    }
    pub(super) fn expand<'a>(
        &'a self,
        states: &[&'a str],
        inputs: &[Input<'a>],
        replies: &[(&str, Answer<'a>)],
    ) -> Result<Box<[Transition<'a>]>> {
        self.check_size(states.len(), inputs.len())?;
        self.cells
            .get()?
            .iter()
            .enumerate()
            .map(|(i, cell)| {
                let cell = match *cell {
                    None => Cell::Absent,
                    Some((out, cost, next)) => Cell::Step {
                        answer: index(replies, out)?.1,
                        cost,
                        after: index(states, next)?,
                    },
                };
                Ok(Transition {
                    before: states[i / inputs.len()],
                    input: inputs[i % inputs.len()],
                    cell,
                    session: &self.session,
                })
            })
            .collect()
    }

    pub(super) fn table<'a>(
        &'a self,
        states: &'a [&'a str],
        inputs: &'a [Input<'a>],
        rows: &'a [Transition<'a>],
    ) -> Result<Table<'a>> {
        Ok(Table {
            owner: &self.owner,
            initial: index(states, self.initial)?,
            session: &self.session,
            unit: &self.unit,
            states,
            inputs,
            rows,
        })
    }
}

pub(super) fn frame(reader: impl Read, digest: &mut Option<String>) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    reader
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Reject::Io)?;
    if bytes.len() > MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    *digest = Some(blake3::hash(&bytes).to_hex().to_string());
    Ok(bytes)
}
