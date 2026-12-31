//! Translate typed causes once, at the client boundary. Never inspect
//! sender-controlled bytes to recover missing coordinates.
use super::{Plan, Selector, Value, branch, io, json, wire};
use serde::Serialize;
use verum_common::Maybe;
use verum_proof::difference::Failure;
use verum_source_proof::guard_intent::{
    Error,
    plan::difference::{ReplayError, symbolic::CompleteError},
};

#[derive(Debug, Default, Serialize)]
struct Address {
    ordinal: Maybe<usize>,
    slot: Maybe<usize>,
    component: Maybe<usize>,
    branch: Maybe<usize>,
    row: Maybe<usize>,
}

#[derive(Debug)]
pub(super) struct Diagnostic {
    outcome: &'static str,
    code: &'static str,
    address: Address,
}

pub(super) fn invalid(code: &'static str) -> Diagnostic {
    Diagnostic {
        outcome: "unknown",
        code,
        address: Address::default(),
    }
}

pub(super) fn unsupported(code: &'static str) -> Diagnostic {
    Diagnostic {
        outcome: "unsupported",
        ..invalid(code)
    }
}

impl Diagnostic {
    pub(super) fn response(&self) -> Value {
        json!({"outcome":self.outcome,"code":self.code,"reason":self.code,"address":self.address})
    }

    fn at(mut self, ordinal: usize, slot: usize, component: usize) -> Self {
        self.address.ordinal = Some(ordinal);
        self.address.slot = Some(slot);
        self.address.component = Some(component);
        self
    }

    // Count only on failure, in the same slot/conjunct order as Complete.
    // Do not call Complete::prepare here: other components may be unsupported.
    pub(super) fn at_selection(self, plan: &Plan, slot: usize, component: usize) -> Self {
        if plan
            .ensures
            .get(slot)
            .and_then(|s| s.conjuncts.get(component))
            .is_none()
        {
            return self;
        }
        let previous: usize = plan
            .ensures
            .iter()
            .take(slot)
            .map(|s| s.conjuncts.len())
            .sum();
        self.at(previous + component, slot, component)
    }

    fn row(mut self, row: usize) -> Self {
        self.address.row = Some(row);
        self
    }

    fn branch(mut self, branch: usize) -> Self {
        self.address.branch = Some(branch);
        self
    }
}

impl From<io::Error> for Diagnostic {
    fn from(_: io::Error) -> Self {
        invalid("io")
    }
}
impl From<serde_json::Error> for Diagnostic {
    fn from(_: serde_json::Error) -> Self {
        invalid("encoding")
    }
}

pub(super) fn query(e: Error) -> Diagnostic {
    match e {
        Error::Missing => invalid("invalid_arm"),
        other => projection(other),
    }
}

pub(super) fn projection(e: Error) -> Diagnostic {
    use Error::*;
    invalid(match e {
        Parse => "source_parse_error",
        Limit => "resource_exhausted",
        Unsupported => return unsupported("unsupported_projection"),
        UnknownParameter => "unknown_parameter",
        WrongType => "wrong_type",
        Duplicate => "duplicate",
        Missing => "missing_component",
        InvalidSpan => "invalid_span",
        ChangedContext => "changed_context",
        ChangedRoot => "changed_root",
    })
}

pub(super) fn inventory(e: CompleteError, selectors: &[Selector<'_>]) -> Diagnostic {
    let (ordinal, error) = match e {
        CompleteError::Count { .. } => return invalid("inventory_count"),
        CompleteError::Selector { ordinal } => (ordinal, invalid("selector_mismatch")),
        CompleteError::Component { ordinal, error } => (ordinal, replay(error)),
        CompleteError::InconsistentDomain { ordinal } => (ordinal, invalid("inconsistent_domain")),
    };
    match selectors.get(ordinal) {
        Some(expected) => error.at(ordinal, expected.slot, expected.component),
        None => error,
    }
}

pub(super) fn replay(e: ReplayError) -> Diagnostic {
    match e {
        // The symbolic target has already been selected and the verifier
        // generated the arm list. Missing here is a short violation list.
        ReplayError::Projection(Error::Missing) => invalid("missing_arm"),
        ReplayError::Projection(cause) => projection(cause),
        ReplayError::TrailingPacket => invalid("trailing_packet"),
        ReplayError::Packet(cause) => invalid(match cause {
            wire::Error::Malformed => "malformed",
            wire::Error::WrongProfile => "wrong_profile",
            wire::Error::WrongChecker => "wrong_checker",
            wire::Error::WrongInputOrEncoding => "wrong_input_or_encoding",
            wire::Error::ResourceExhausted => "resource_exhausted",
            wire::Error::Replay(error) => return split(error),
        }),
    }
}

fn split(e: branch::Error) -> Diagnostic {
    use branch::Error::*;
    match e {
        WrongInput => invalid("wrong_input"),
        ResourceExhausted => invalid("resource_exhausted"),
        UnsupportedSort => unsupported("unsupported_sort"),
        EmptyRow(i) => invalid("empty_row").row(i),
        MissingVariable(i) => invalid("missing_variable").row(i),
        NotDifference(i) => unsupported("not_difference").row(i),
        ArithmeticRange(i) => invalid("arithmetic_range").row(i),
        Coverage => invalid("coverage"),
        Branch(i, cause) => difference(cause).branch(i),
        WrongModel(i) => invalid("wrong_model").branch(i),
    }
}

fn difference(e: Failure) -> Diagnostic {
    use Failure::*;
    match e {
        WrongInput => invalid("wrong_input"),
        InvalidLabel => invalid("invalid_label"),
        UnsupportedSort => unsupported("unsupported_sort"),
        UnsupportedRow(i) => unsupported("unsupported_row").row(i),
        MissingVariable(i) => invalid("missing_variable").row(i),
        IncompleteModel => invalid("incomplete_model"),
        FalseRow(i) => invalid("false_row").row(i),
        InactiveRow(i) => invalid("inactive_row").row(i),
        IllegalReverse(i) => invalid("illegal_reverse").row(i),
        BrokenCycle => invalid("broken_cycle"),
        NonnegativeCycle => invalid("nonnegative_cycle"),
        ArithmeticRange => invalid("arithmetic_range"),
        ResourceExhausted => invalid("resource_exhausted"),
    }
}
