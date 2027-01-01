//! Separate registration of physical word masks for a paid-embedding plan.
//! No paths, answers, or stdin. A checked scope neither derives the relation
//! from the masks nor establishes existence or uniqueness of an embedding.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsStr,
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{paid_embedding as model, paid_embedding_scope as scope, paid_suffix};
use wire::Object;

const PROFILE: &str = "verum-ascii-embedding-scope/1";

fn identity() -> Value {
    fn bind(context: &str, parent: blake3::Hash, fields: &[&str]) -> blake3::Hash {
        let mut h = blake3::Hasher::new_derive_key(context);
        h.update(parent.as_bytes());
        for field in fields {
            h.update(&(field.len() as u64).to_le_bytes());
            h.update(field.as_bytes());
        }
        h.finalize()
    }
    // Match the unchanged paid-embedding --identity. That client does not
    // include this file or the separate scope module in its checker ID.
    let base = bind(
        "Verum ASCII monotone embedding checker v1",
        paid_suffix::checker_identity(),
        &[
            model::PROFILE,
            include_str!("paid-embedding.rs"),
            include_str!("../src/paid_embedding.rs"),
            include_str!("credit_wire/mod.rs"),
            include_str!("graph_replay/wire.rs"),
        ],
    );
    let checker = bind(
        "Verum ASCII embedding scope checker v1",
        base,
        &[
            PROFILE,
            include_str!("paid-embedding-scope.rs"),
            include_str!("../src/paid_embedding_scope.rs"),
        ],
    );
    json!({"profile":PROFILE,"checker":checker.to_hex().as_str(),
           "plan_profile":model::PROFILE,"plan_checker":base.to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sequence {
    owner: Name,
    text: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    left: Object<Sequence>,
    right: Object<Sequence>,
    relation: Rows<u8, 16384>,
    #[serde(rename = "budget")]
    _budget: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Token {
    word: Name,
    start: usize,
    end: usize,
    selected: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Count {
    word: Name,
    total: usize,
    selected: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Inventory {
    owner: Name,
    mask: Rows<usize, 128>,
    counts: Rows<Object<Count>, 128>,
    words: Rows<Object<Token>, 128>,
}

impl Inventory {
    fn counts(&self) -> Result<Box<[scope::Count<'_>]>> {
        Ok(self
            .counts
            .get()?
            .iter()
            .map(|Object(x)| scope::Count {
                word: &x.word,
                total: x.total,
                selected: x.selected,
            })
            .collect())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registration {
    profile: Name,
    checker: Name,
    closed: bool,
    plan_blake3: Name,
    root: Name,
    left: Object<Inventory>,
    right: Object<Inventory>,
}

fn read<T: DeserializeOwned>(
    file: &OsStr,
    expected: &OsStr,
    out: &mut Value,
    field: &str,
) -> Result<T> {
    let expected = expected.to_str().ok_or(Reject::Malformed)?;
    hash(expected)?;
    let mut actual = None;
    let bytes = frame(File::open(file).map_err(|_| Reject::Io)?, &mut actual)?;
    out[field] = json!(actual);
    if actual.as_deref() != Some(expected) {
        return Err(Reject::ApprovalMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|v| v.0)
        .map_err(|_| Reject::Malformed)
}

fn run(args: &[std::ffi::OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("plan");
    let p: Plan = read(&args[0], &args[1], out, "plan_blake3")?;
    if out["plan_profile"] != p.profile.as_ref() {
        return Err(Reject::ProfileMismatch);
    }
    if out["plan_checker"] != p.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    let root = hash(&p.root)?;
    let matrix = p
        .relation
        .get()?
        .iter()
        .map(|cell| match cell {
            0 => Ok(model::Cell::Forbidden),
            1 => Ok(model::Cell::Allowed),
            2 => Ok(model::Cell::Unknown),
            _ => Err(Reject::Malformed),
        })
        .collect::<Result<Box<[_]>>>()?;
    let plan = model::Plan {
        left: model::Sequence {
            owner: &p.left.0.owner,
            text: &p.left.0.text,
        },
        right: model::Sequence {
            owner: &p.right.0.owner,
            text: &p.right.0.text,
        },
        relation: &matrix,
        closed: p.closed,
    };
    match plan.pin() {
        Ok(actual) if actual == root => out["root"] = json!(p.root),
        Ok(_) => {
            out["reason"] = json!("root_mismatch");
            return Ok(());
        }
        Err(model::Failure::Limit) => return Err(Reject::ResourceExhausted),
        Err(model::Failure::Incomplete) => return Err(Reject::Incomplete),
        Err(model::Failure::Unsupported) => return Err(Reject::Unsupported),
        Err(model::Failure::ExtraCells) => {
            out["reason"] = json!("extra_cells");
            return Ok(());
        }
        Err(_) => return Err(Reject::InvalidScope),
    }

    out["stage"] = json!("scope");
    let s: Registration = read(&args[2], &args[3], out, "scope_blake3")?;
    if out["profile"] != s.profile.as_ref() {
        return Err(Reject::ProfileMismatch);
    }
    if out["checker"] != s.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    hash(&s.plan_blake3)?;
    if out["plan_blake3"] != s.plan_blake3.as_ref() || hash(&s.root)? != root {
        out["reason"] = json!("plan_mismatch");
        return Ok(());
    }
    if !s.closed {
        return Err(Reject::Incomplete);
    }
    let l = &s.left.0;
    let r = &s.right.0;
    let lc = l.counts()?;
    let rc = r.counts()?;
    let scopes = [
        scope::Scope {
            mask: l.mask.get()?,
            counts: &lc,
            closed: s.closed,
        },
        scope::Scope {
            mask: r.mask.get()?,
            counts: &rc,
            closed: s.closed,
        },
    ];
    if let Err(error) = scope::check(plan, root, scopes) {
        use scope::Error::*;
        let (reason, side) = match error {
            Mask(i) => ("mask", i),
            Inventory(i) => ("inventory", i),
            Multiplicity { side, group } => {
                out["group"] = json!(group);
                ("multiplicity", side)
            }
            Plan(_) => return Err(Reject::InvalidScope),
        };
        out["reason"] = json!(reason);
        out["side"] = json!(side);
        return Ok(());
    }

    // The plan parser validated the entire ASCII strings. Reconstruct all
    // physical sites, even unselected occurrences of an identical spelling.
    for (side, (seq, decl)) in [(plan.left, l), (plan.right, r)].into_iter().enumerate() {
        let words = decl.words.get()?;
        let text = seq.text;
        let body = text.trim_ascii_end().trim_end_matches('?');
        if decl.owner.as_ref() != seq.owner || words.len() != body.split_ascii_whitespace().count()
        {
            out["reason"] = json!(if decl.owner.as_ref() != seq.owner {
                "owner"
            } else {
                "coverage"
            });
            out["side"] = json!(side);
            return Ok(());
        }
        for (i, (token, Object(w))) in body.split_ascii_whitespace().zip(words).enumerate() {
            let start = token.as_ptr().addr() - text.as_ptr().addr();
            let selected = scopes[side].mask.binary_search(&i).is_ok();
            if w.start != start
                || w.end != start + token.len()
                || w.word.as_ref() != token
                || w.selected != selected
            {
                out["reason"] = json!(if w.selected != selected {
                    "selection"
                } else {
                    "word_site"
                });
                out["side"] = json!(side);
                out["index"] = json!(i);
                return Ok(());
            }
        }
    }
    out["outcome"] = json!("checked_scope");
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(6).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, ..] if flag == "--freeze" && args.len() == 5 => {
            out["outcome"] = json!("unknown");
            if let Err(err) = run(&args[1..], &mut out) {
                out["reason"] = json!(err);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!("usage: paid-embedding-scope --identity | --freeze PLAN PPIN SCOPE SPIN");
            return ExitCode::from(2);
        }
    };
    let mut stdout = io::stdout().lock();
    if serde_json::to_writer(&mut stdout, &out).is_err()
        || stdout.write_all(b"\n").is_err()
        || stdout.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
