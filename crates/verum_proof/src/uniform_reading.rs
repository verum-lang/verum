//! Finite replay of the Good/issue side of UniformReading. The reviewer
//! supplies the live occurrence list and complete alphabets independently.
//! Row, form, selector, outcome and command references are zero-based positions.
//! IDs are opaque and scoped by an independently approved source manifest.
//! No inference about extraction, a larger domain, or the Lean theorem.

const WIDTH: usize = u128::BITS as usize;
const ROWS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Row<'a> {
    pub source: (u64, u64), // document and occurrence
    pub form: usize,
    pub allowed: u128,    // selector mask
    pub read: &'a [u128], // complete outcome mask for each selector
    pub ok: u128,         // command mask, including physical addresses
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Input<'a> {
    pub scope: &'a str,
    pub forms: &'a [u64],
    pub selectors: &'a [u64],
    pub outcomes: &'a [u64], // IDs of whole observations, never marginals
    pub commands: &'a [(u64, u64)], // ordered (value, physical address)
    pub rows: &'a [Row<'a>],
}

pub enum Goal<'a> {
    Finite(Input<'a>),
    Universal,
}

#[derive(Clone, Copy)]
pub struct Choice<'a> {
    pub selector: usize,
    /// One slot per complete outcome. None exactly for unoccupied cells.
    pub issue: &'a [Option<usize>],
}

#[derive(Clone, Copy)]
pub enum Obstruction<'a> {
    Forbidden(usize),
    Unavailable(usize),
    /// A row in this cell, plus a row excluding each physical command.
    /// The occupancy witness is required even with no commands.
    NoCommand {
        outcome: usize,
        live: usize,
        against: &'a [usize],
    },
}

#[derive(Clone, Copy)]
pub enum Proof<'a> {
    Table(&'a [Option<Choice<'a>>]),
    Blocked {
        form: usize,
        reasons: &'a [Obstruction<'a>],
    },
}

pub struct Evidence<'a> {
    pub input: Input<'a>,
    pub proof: Proof<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Uniform,
    Blocked { form: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unsupported,
    ResourceExhausted,
    InvalidScope,
    InputMismatch,
    InvalidTable,
    InvalidObstruction,
}

#[derive(Debug)]
pub struct Checked<'a> {
    input: Input<'a>,
    outcome: Outcome,
}

impl<'a> Checked<'a> {
    pub fn input(&self) -> Input<'a> {
        self.input
    }
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
}

fn all(n: usize) -> u128 {
    if n == WIDTH {
        u128::MAX
    } else {
        (1u128 << n) - 1
    }
}

fn distinct<T: Eq>(xs: &[T]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

impl Input<'_> {
    fn validate(self) -> Result<(), Failure> {
        if self.scope.len() > 65_536
            || self.rows.len() > ROWS
            || [
                self.forms.len(),
                self.selectors.len(),
                self.outcomes.len(),
                self.commands.len(),
            ]
            .into_iter()
            .any(|n| n > WIDTH)
        {
            return Err(Failure::ResourceExhausted);
        }
        // Injective alphabets for this finite representation. Repeated row
        // occurrences remain separate by position, even across documents.
        if self.scope.is_empty()
            || !distinct(self.forms)
            || !distinct(self.selectors)
            || !distinct(self.outcomes)
            || !distinct(self.commands)
        {
            return Err(Failure::InvalidScope);
        }
        let selectors = all(self.selectors.len());
        let outcomes = all(self.outcomes.len());
        let commands = all(self.commands.len());
        for row in self.rows {
            if row.form >= self.forms.len()
                || row.read.len() != self.selectors.len()
                || row.allowed & !selectors != 0
                || row.ok & !commands != 0
                || row.read.iter().any(|m| m & !outcomes != 0)
            {
                return Err(Failure::InvalidScope);
            }
        }
        Ok(())
    }

    fn uniform(self, table: &[Option<Choice<'_>>]) -> bool {
        if table.len() != self.forms.len() {
            return false;
        }
        for (f, entry) in table.iter().enumerate() {
            let mut rows = self.rows.iter().filter(|w| w.form == f).peekable();
            if rows.peek().is_none() {
                if entry.is_some() {
                    return false;
                }
                continue;
            }
            let Some(choice) = entry else { return false };
            let s = choice.selector;
            if s >= self.selectors.len() || choice.issue.len() != self.outcomes.len() {
                return false;
            }
            let mut common = [all(self.commands.len()); WIDTH];
            let mut seen = 0u128;
            for w in rows {
                let mut mask = w.read[s];
                if w.allowed & (1 << s) == 0 || mask == 0 {
                    return false;
                }
                seen |= mask;
                while mask != 0 {
                    common[mask.trailing_zeros() as usize] &= w.ok;
                    mask &= mask - 1;
                }
            }
            for (o, &issued) in choice.issue.iter().enumerate() {
                // issue uses the first jointly legal command in list order.
                if seen & (1 << o) == 0 {
                    if issued.is_some() {
                        return false;
                    }
                } else if common[o] == 0 || issued != Some(common[o].trailing_zeros() as usize) {
                    return false;
                }
            }
        }
        true
    }

    fn blocked(self, form: usize, reasons: &[Obstruction<'_>]) -> bool {
        if reasons.len() != self.selectors.len() || !self.rows.iter().any(|w| w.form == form) {
            return false;
        }
        let row = |i: usize| self.rows.get(i).filter(|w| w.form == form);
        reasons.iter().enumerate().all(|(s, why)| match *why {
            Obstruction::Forbidden(i) => row(i).is_some_and(|w| w.allowed & (1 << s) == 0),
            Obstruction::Unavailable(i) => row(i).is_some_and(|w| w.read[s] == 0),
            Obstruction::NoCommand {
                outcome,
                live,
                against,
            } => {
                if outcome >= self.outcomes.len() || against.len() != self.commands.len() {
                    return false;
                }
                let cell = |i| row(i).filter(|w| w.read[s] & (1 << outcome) != 0);
                cell(live).is_some()
                    && against
                        .iter()
                        .enumerate()
                        .all(|(c, &i)| cell(i).is_some_and(|w| w.ok & (1 << c) == 0))
            }
        })
    }
}

pub fn replay<'a>(goal: Goal<'a>, offered: &Evidence<'_>) -> Result<Checked<'a>, Failure> {
    let Goal::Finite(input) = goal else {
        return Err(Failure::Unsupported);
    };
    input.validate()?;
    // Equality with a bounded expected slice compares lengths before contents.
    if offered.input != input {
        return Err(Failure::InputMismatch);
    }
    let outcome = match offered.proof {
        Proof::Table(table) => {
            if !input.uniform(table) {
                return Err(Failure::InvalidTable);
            }
            Outcome::Uniform
        }
        Proof::Blocked { form, reasons } => {
            if !input.blocked(form, reasons) {
                return Err(Failure::InvalidObstruction);
            }
            Outcome::Blocked { form }
        }
    };
    Ok(Checked { input, outcome })
}
