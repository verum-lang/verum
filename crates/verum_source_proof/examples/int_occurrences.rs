//! Export the checked mathematical-Int point prefix with occurrence addresses.
//! int_occurrences NAME PLAN_SHA256 '[1,0]' DOMAIN [PACKET ...] < source.vr
//!
//! To construct an external solver input before any evidence exists, use
//! int_occurrences --request domain NAME PLAN_SHA256 '[1,0]' < source.vr
//! or replace domain with '[slot,component]' (zero-based). The output is
//! exactly the Request whose SHA-256 appears in the report, without an LF.
//! The two indices select one negated postcondition with the body included.
//! A request alone cannot attest that this input is in the domain.
//! --identity prints the branch profile, checker and canonical reader pins.
//!
//! Prefix the command arguments with --review REPORT.json for receiver-side
//! replay. Pass the reviewed source, name, plan pin, argument values and full
//! available packet sequence independently. The report must match the exact
//! export bytes including a single LF. Success emits the regenerated export.
//! A matched incomplete or refuted prefix remains incomplete or refuted.
//!
//! Pin the exact stdout of an independently reviewed int_plan NAME (including
//! its final LF), the executable and the argument tuple outside the packet set.
//! DOMAIN and each ordered component packet are raw difference_branch_load
//! files. Use only the complete JSON from a successful exit. Run untrusted
//! data under a bounded supervisor. No solver, source or CLI verdict follows.
//!
//! Ordinals are zero-based. Spans are half-open UTF-8 byte ranges of expressions.
//! component_count counts leaves of this ensures in source order. The
//! component_span is copied directly from its pinned formula. Parentheses
//! around a leaf remain part of its physical range. No logical rewrites.
//! For occurrence n read prefix.components[n] for status and packet SHA, and
//! follow formula_pointer into this document for postfix and component span.
//! request_sha256 covers the canonical submitted Request in the packet, not
//! the evidence. Unsubmitted entries give only the reason for withholding
//! credit in this replay. They make no claim about external execution.
use serde::Serialize;
use std::{
    fs::File,
    io::{self, BufRead, BufReader, Read, Write},
};
use verum_common::{List, Maybe, Text};
use verum_proof::admission::MAX_BYTES;
use verum_source_proof::{
    SourceSpan,
    guard_intent::plan::{
        Plan, build_integer,
        difference::{BoundPlan, ComponentState, Outcome, PrefixReport, Query},
    },
    sha256,
};

#[derive(Serialize)]
struct Mapping {
    source_manifest_sha256: Text,
    request_sha256: Text,
}

#[derive(Serialize)]
struct Occurrence<'a> {
    ordinal: usize,
    ensures_index: usize,
    ensures_id: &'a str,
    ensures_span: &'a SourceSpan,
    component_index: usize,
    component_count: usize,
    component_span: &'a SourceSpan,
    component_id: &'a str,
    formula_pointer: Text,
    mapped_vc: Maybe<Mapping>,
    unsubmitted_reason: Maybe<&'static str>,
}

#[derive(Serialize)]
struct Export<'a> {
    int_plan_sha256: &'a str,
    ensures_count: usize,
    domain_vc: Mapping,
    prefix: PrefixReport<'a>,
    occurrences: List<Occurrence<'a>>,
}

fn invalid(error: impl std::fmt::Debug) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{error:?}"))
}

fn approved(source: &str, name: &str, pin: &str) -> io::Result<Plan> {
    let plan = build_integer(source, name).map_err(invalid)?;
    let mut bytes = serde_json::to_vec(&plan)?;
    bytes.push(b'\n');
    if sha256(&bytes) != pin {
        return Err(invalid("plan_mismatch"));
    }
    Ok(plan)
}

fn mapping(bound: &BoundPlan<'_>, query: Query<'_>) -> io::Result<Mapping> {
    bound
        .with_request(query, |vc| {
            Ok(Mapping {
                source_manifest_sha256: hex::encode(vc.source_manifest_sha256).into(),
                request_sha256: sha256(&serde_json::to_vec(&vc)?).into(),
            })
        })
        .map_err(invalid)?
}

fn export<'a>(
    bound: &'a BoundPlan<'_>,
    pin: &'a str,
    domain: &[u8],
    packets: &[&[u8]],
) -> io::Result<Export<'a>> {
    let prefix = bound.replay_prefix(domain, packets).map_err(invalid)?;
    let mut occurrences = List::new();
    for slot in &prefix.plan.ensures {
        for part in &slot.conjuncts {
            let ordinal = occurrences.len();
            let Some((id, state)) = prefix.components.get(ordinal) else {
                return Err(invalid("incomplete_inventory"));
            };
            if *id != part.id.as_str() {
                return Err(invalid("component_mismatch"));
            }
            let (mapped_vc, unsubmitted_reason) = match state {
                ComponentState::Replayed { .. } => (
                    Some(mapping(
                        bound,
                        Query::Violation {
                            slot: slot.index,
                            component: part.index,
                        },
                    )?),
                    None,
                ),
                ComponentState::Unsubmitted => (
                    None,
                    Some(match prefix.outcome {
                        Outcome::OutsideDomain => "outside_domain",
                        Outcome::Counterexample => "after_counterexample",
                        Outcome::Incomplete => "missing_packet",
                        Outcome::NoViolationAtPoint => return Err(invalid("incomplete_inventory")),
                    }),
                ),
            };
            occurrences.push(Occurrence {
                ordinal,
                ensures_index: slot.index,
                ensures_id: slot.id.as_str(),
                ensures_span: &slot.span,
                component_index: part.index,
                component_count: slot.conjuncts.len(),
                component_span: &part.formula.span,
                component_id: *id,
                formula_pointer: format!(
                    "/prefix/plan/ensures/{}/conjuncts/{}/formula",
                    slot.index, part.index
                )
                .into(),
                mapped_vc,
                unsubmitted_reason,
            });
        }
    }
    if occurrences.len() != prefix.components.len() {
        return Err(invalid("incomplete_inventory"));
    }
    Ok(Export {
        int_plan_sha256: pin,
        ensures_count: prefix.plan.ensures.len(),
        domain_vc: mapping(bound, Query::Domain)?,
        prefix,
        occurrences,
    })
}

fn read(input: impl Read, left: &mut usize) -> io::Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(*left as u64 + 1), &mut bytes)?;
    *left = left
        .checked_sub(bytes.len())
        .ok_or_else(|| invalid("input_limit"))?;
    Ok(bytes)
}

fn emit(report: &Export<'_>, mut out: impl Write) -> io::Result<()> {
    serde_json::to_writer(&mut out, report)?;
    writeln!(out)?;
    out.flush()
}

// Compare against a fresh replay in occurrence order. The submitted JSON
// never selects inputs, packet count or outcomes. Read at most the expected
// encoding plus one bounded buffer, even for a malformed or infinite suffix.
fn review(expected: &Export<'_>, submitted: impl BufRead) -> io::Result<()> {
    struct Compare<R>(R);
    impl<R: BufRead> Write for Compare<R> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if bytes.is_empty() {
                return Ok(0);
            }
            let actual = self.0.fill_buf()?;
            let n = bytes.len().min(actual.len());
            if n == 0 || bytes[..n] != actual[..n] {
                return Err(invalid("report_mismatch"));
            }
            self.0.consume(n);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut compare = Compare(submitted);
    emit(expected, &mut compare)?;
    if !compare.0.fill_buf()?.is_empty() {
        return Err(invalid("trailing_report_data"));
    }
    Ok(())
}

fn request_bytes(bound: &BoundPlan<'_>, selector: &str) -> io::Result<List<u8>> {
    let query = if selector == "domain" {
        Query::Domain
    } else {
        let [slot, component]: [usize; 2] = serde_json::from_str(selector)?;
        Query::Violation { slot, component }
    };
    let bytes = bound
        .with_request(query, |request| serde_json::to_vec(&request))
        .map_err(invalid)??;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("request_limit"));
    }
    Ok(bytes.into())
}

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    if args.next_if(|arg| arg == "--identity").is_some() {
        if args.next().is_some() {
            return Err(invalid("unexpected_argument"));
        }
        use verum_proof::{difference_branch, difference_branch_load};
        let pins = serde_json::json!({
            "profile": difference_branch::PROFILE,
            "checker": difference_branch::checker_identity().to_hex().as_str(),
            "reader": difference_branch_load::reader_identity().to_hex().as_str(),
        });
        return writeln!(io::stdout().lock(), "{pins}");
    }
    let selector = if args.next_if(|arg| arg == "--request").is_some() {
        Some(
            args.next()
                .and_then(|s| s.into_string().ok())
                .ok_or_else(|| invalid("missing_selector"))?,
        )
    } else {
        None
    };
    let review_path = if selector.is_none() && args.next_if(|arg| arg == "--review").is_some() {
        Some(args.next().ok_or_else(|| invalid("missing_report"))?)
    } else {
        None
    };
    let mut next = || {
        args.next()
            .and_then(|s| s.into_string().ok())
            .ok_or_else(|| invalid("expected NAME PLAN_SHA256 ARGS_JSON DOMAIN [PACKET ...]"))
    };
    let name = next()?;
    let pin = next()?;
    let point = next()?;
    if point.len() > MAX_BYTES {
        return Err(invalid("argument_limit"));
    }
    let point: List<i64> = serde_json::from_str(&point)?;
    let mut remaining = MAX_BYTES;
    let source = read(io::stdin().lock(), &mut remaining)?;
    let source = std::str::from_utf8(source.as_slice()).map_err(invalid)?;
    let plan = approved(source, &name, &pin)?;
    let bound = BoundPlan::bind(source, &plan, &plan, point.as_slice()).map_err(invalid)?;
    if let Some(selector) = selector {
        if args.next().is_some() {
            return Err(invalid("unexpected_evidence"));
        }
        let bytes = request_bytes(&bound, &selector)?;
        let mut out = io::stdout().lock();
        out.write_all(bytes.as_slice())?;
        return out.flush();
    }
    let mut left = MAX_BYTES;
    let domain = read(
        File::open(args.next().ok_or_else(|| invalid("missing_domain"))?)?,
        &mut left,
    )?;
    let mut data = List::new();
    let count: usize = plan.ensures.iter().map(|slot| slot.conjuncts.len()).sum();
    for path in args {
        if data.len() >= count {
            return Err(invalid("packet_limit"));
        }
        data.push(read(File::open(path)?, &mut left)?);
    }
    let packets: List<_> = data.iter().map(List::as_slice).collect();
    let report = export(&bound, &pin, domain.as_slice(), packets.as_slice())?;
    if let Some(path) = review_path {
        review(&report, BufReader::new(File::open(path)?))?;
    }
    emit(&report, io::stdout().lock())
}

#[cfg(test)]
#[path = "../tests/occurrences/cases.rs"]
mod tests;
