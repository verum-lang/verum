//! Produce an ordered preflight manifest for a whole supported source file.
//!
//! proof-inventory NAME ... < source > review.json
//! proof-inventory --review review.json NAME ... < source
//!
//! The reviewer supplies every name in source order, independently of the
//! report. Protect the review file and the client separately. Review compares
//! exact bytes including LF. Exit 0 means inventory equality or generation,
//! even if some projections are unsupported. Exit 2 gives no inventory.
//!
//! "int", "affine" and "split" require whole-function planning for all
//! inputs. A "split" branch may require a separate proof of inactivity.
//! A single point never contributes to this inventory. "guard" means
//! Obligation::from_selection built this occurrence's symbolic type. None implies
//! availability of evidence, reachability, arithmetic semantics or replay.
//! No complete source inventory is issued for unsupported source syntax.
//! Apply host resource limits when handling untrusted source.
use serde_json::json;
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Maybe, Set, Text};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    finite::implication::ordered::Obligation,
    guard_intent::{
        Error, Primitive,
        plan::{
            IntOp, Op,
            difference::{
                affine::{
                    Definition, Failure,
                    conditional::{Scope as SplitScope, Split},
                },
                symbolic::Complete,
            },
            file::{FilePlan, Scope, Selection},
        },
    },
    sha256,
};

type Result<T> = std::result::Result<T, &'static str>;
const SCHEMA: &str = "verum-source-inventory/1";

fn cause(error: Error) -> &'static str {
    match error {
        Error::Unsupported => "unsupported_source",
        Error::Limit => "resource_exhausted",
        Error::Parse => "source_parse_error",
        Error::Duplicate => "duplicate",
        Error::Missing => "missing",
        Error::WrongType => "wrong_type",
        Error::UnknownParameter => "unknown_parameter",
        Error::InvalidSpan => "invalid_span",
        Error::ChangedContext => "changed_context",
        Error::ChangedRoot => "changed_root",
    }
}

fn support<T>(
    projection: std::result::Result<T, Error>,
    kind: &'static str,
) -> Result<&'static str> {
    match projection {
        Ok(_) => Ok(kind),
        Err(Error::Unsupported) => Ok("unsupported"),
        Err(error) => Err(cause(error)),
    }
}

// Choose a second projection only for syntax outside the general
// difference language. Each decision is fixed by the source before replay.
// In particular an activation model cannot select a pointwise client.
fn integer_client(selection: Selection<'_>) -> Result<(&'static str, &'static str)> {
    match Complete::from_selection(selection) {
        Ok(_) => return Ok(("symbolic-int", "int")),
        Err(Error::Unsupported) => {}
        Err(error) => return Err(cause(error)),
    }
    let body = &selection.plan().context.result_equals.postfix;
    let checked = match body.last() {
        Some(Op::Integer(IntOp::Select)) => {
            Split::from_selection(selection, SplitScope::All).map(|_| ("affine-split", "split"))
        }
        _ => Definition::from_selection(selection)
            .and_then(|def| def.complete().map_err(|error| error.cause))
            .map(|_| ("affine-int", "affine")),
    };
    match checked {
        Ok(client) => Ok(client),
        Err(
            Failure::Unsupported | Failure::NotDifference | Failure::Source(Error::Unsupported),
        ) => Ok(("symbolic-int", "unsupported")),
        Err(Failure::Source(error)) => Err(cause(error)),
        Err(Failure::ResourceExhausted) => Err("resource_exhausted"),
        Err(Failure::ArithmeticRange) => Err("arithmetic_range"),
        Err(_) => Err("incomplete_inventory"),
    }
}

// Stop during serialization. A file inside the input bound can still
// exceed the packet bound when expanded into named components.
#[derive(Default)]
struct Packet {
    bytes: List<u8>,
    overflow: bool,
}

impl Write for Packet {
    fn write(&mut self, part: &[u8]) -> io::Result<usize> {
        if part.len() >= MAX_BYTES - self.bytes.len() {
            self.overflow = true;
            return Err(io::ErrorKind::WriteZero.into());
        }
        self.bytes.extend_from_slice(part);
        Ok(part.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

// int_plan and the consumers hash compact UTF-8 JSON with one final LF.
fn line(value: &impl serde::Serialize) -> Result<List<u8>> {
    let mut packet = Packet::default();
    serde_json::to_writer(&mut packet, value).map_err(|_| {
        if packet.overflow {
            "byte_limit"
        } else {
            "encoding"
        }
    })?;
    packet.bytes.push(b'\n');
    Ok(packet.bytes)
}

fn pin(value: &impl serde::Serialize) -> Result<Text> {
    Ok(sha256(line(value)?.as_slice()).into())
}

fn inventory(source: &str, names: &[&str]) -> Result<List<u8>> {
    if source.len() > MAX_BYTES || names.len() > MAX_NODES {
        return Err("resource_exhausted");
    }
    if names.is_empty() {
        return Err("missing_names");
    }
    let mut expected = Set::new();
    for &name in names {
        if !expected.insert(name) {
            return Err("duplicate_name");
        }
    }
    let file = FilePlan::prepare(source, Scope::WholeFile).map_err(cause)?;
    let plans = file.plans();
    if plans.len() != names.len() {
        return Err("declaration_count");
    }
    for (plan, &name) in plans.iter().zip(names) {
        if plan.context.owner.declaration != name {
            return Err("declaration_mismatch");
        }
    }
    let whole = pin(&file)?;
    // Each one-name projection repeats the file's declaration list. Bound
    // that expansion even when many tiny declarations fit into one source.
    let mut pin_bytes = 16 * MAX_BYTES;
    let mut functions = List::new();
    let mut total = 0usize;
    let mut unsupported = 0usize;
    for (ordinal, selection) in file.selections().enumerate() {
        let plan = selection.plan();
        let ctx = &plan.context;
        let name = ctx.owner.declaration.as_str();
        let (plan_sha256, profile, int_support) = match ctx.result_type {
            Primitive::Int => {
                let (client, status) = integer_client(selection)?;
                (pin(plan)?, client, Some(status))
            }
            Primitive::Bool => {
                // guard-replay binds a single-name FilePlan, not a bare Plan.
                let single = line(&selection.single())?;
                pin_bytes = pin_bytes
                    .checked_sub(single.len())
                    .ok_or("resource_exhausted")?;
                (sha256(single.as_slice()).into(), "guard-replay", None)
            }
        };
        let mut components = List::new();
        for slot in &plan.ensures {
            for item in &slot.conjuncts {
                let status = match int_support {
                    Some(status) => status,
                    None => support(
                        Obligation::from_selection(selection, slot.index, item.index),
                        "guard",
                    )?,
                };
                unsupported += usize::from(status == "unsupported");
                components.push(json!({
                    "ordinal":components.len(),"slot":slot.index,"component":item.index,
                    "ensures_id":slot.id,"ensures_span":slot.span,
                    "id":item.id,"span":item.formula.span,"postfix":item.formula.postfix,
                    "support":status
                }));
            }
        }
        if components.is_empty() {
            return Err("missing_components");
        }
        total += components.len();
        functions.push(json!({
            "ordinal":ordinal,"declaration":name,"span":ctx.owner.span,
            "arithmetic":ctx.arithmetic, "parameters":ctx.parameters,
            "body":ctx.result_equals, "requires":ctx.requires,
            "declared_mode":ctx.declared_mode,"result_type":ctx.result_type,
            "planner":plan.schema,"plan_sha256":plan_sha256,"client":profile,
            "input_domain":plan.input_domain,"ensures_count":plan.ensures.len(),
            "components":components
        }));
    }
    let first = plans.first().ok_or("missing")?;
    line(&json!({
        "schema":SCHEMA,"stage":"planning_only","whole_file":true,
        "source_sha256":first.context.owner.sha256,"file_plan_sha256":whole,
        "elaborator":first.context.elaborator,"native_checker":first.context.checker,
        "int_checker":branch::checker_identity().to_hex().as_str(),
        "int_reader":wire::reader_identity().to_hex().as_str(),
        "component_count":total,"unsupported_count":unsupported,"functions":functions
    }))
}

fn review(source: &str, names: &[&str], reported: Maybe<&[u8]>) -> Result<List<u8>> {
    let approved = inventory(source, names)?;
    if reported.is_some_and(|bytes| bytes != approved.as_slice()) {
        return Err("inventory_mismatch");
    }
    Ok(approved)
}

fn read(input: impl Read) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(MAX_BYTES as u64 + 1), &mut bytes).map_err(|_| "io")?;
    if bytes.len() > MAX_BYTES {
        return Err("byte_limit");
    }
    Ok(bytes)
}

fn command() -> Result<()> {
    let mut args = env::args_os().skip(1).peekable();
    let path = if args.next_if(|s| s == "--review").is_some() {
        Some(args.next().ok_or("missing_review_path")?)
    } else {
        None
    };
    let mut owned = List::<Text>::new();
    let mut left = MAX_BYTES;
    for arg in args {
        let name = arg.to_str().ok_or("non_utf8_name")?;
        if owned.len() >= MAX_NODES {
            return Err("resource_exhausted");
        }
        left = left.checked_sub(name.len()).ok_or("byte_limit")?;
        owned.push(name.into());
    }
    let names: List<_> = owned.iter().map(Text::as_str).collect();
    let bytes = read(io::stdin().lock())?;
    let source = std::str::from_utf8(bytes.as_slice()).map_err(|_| "non_utf8_source")?;
    let packet = path
        .map(|path| read(File::open(path).map_err(|_| "io")?))
        .transpose()?;
    let data = review(
        source,
        names.as_slice(),
        packet.as_ref().map(List::as_slice),
    )?;
    let mut out = io::stdout().lock();
    out.write_all(data.as_slice())
        .and_then(|_| out.flush())
        .map_err(|_| "io")
}

fn main() -> ExitCode {
    match command() {
        Ok(()) => ExitCode::SUCCESS,
        Err(code) => {
            let outcome = if code == "unsupported_source" {
                "unsupported"
            } else {
                "unknown"
            };
            eprintln!("{}", json!({"schema":SCHEMA,"outcome":outcome,"code":code}));
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
#[path = "../tests/proof_inventory/cases.rs"]
mod tests;
