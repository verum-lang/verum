//! Shared, bounded admission for the anchor and its consumers.
//! File pins are external. A packet never supplies its own approved plan.
use super::{credit_wire, wire};
use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{
    Deserialize, Deserializer,
    de::{self, Visitor},
};
use serde_json::{Value, json};
use std::{
    ffi::{OsStr, OsString},
    fmt,
    fs::File,
};
use verum_proof::{
    admission::MAX_BYTES,
    paid_embedding as path, paid_embedding_anchor as anchor,
    paid_embedding_extension::{self as ext, Error},
    paid_embedding_relation as relation, paid_embedding_scope as scope,
    paid_embedding_slots as slots,
    paid_provenance::renaming::Atom,
    paid_suffix::{self, Span},
};
use wire::Object;

fn extension_identity() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII embedding extension checker v1");
    h.update(paid_suffix::checker_identity().as_bytes());
    for s in [
        ext::PROFILE,
        include_str!("../paid-embedding-extension.rs"),
        include_str!("../../src/paid_embedding.rs"),
        include_str!("../../src/paid_embedding_scope.rs"),
        include_str!("../../src/paid_embedding_slots.rs"),
        include_str!("../../src/paid_embedding_relation.rs"),
        include_str!("../../src/paid_embedding_extension.rs"),
        include_str!("../../src/paid_provenance/renaming.rs"),
        include_str!("../credit_wire/mod.rs"),
        include_str!("../graph_replay/wire.rs"),
    ] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    h.finalize()
}

pub(super) fn identity() -> Value {
    let extension = extension_identity().to_hex();
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII embedding anchor checker v2");
    for text in [
        anchor::PROFILE,
        extension.as_str(),
        include_str!("../paid-embedding-anchor.rs"),
        include_str!("mod.rs"),
        include_str!("../../src/paid_embedding_anchor.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    json!({"profile":anchor::PROFILE,"checker":h.finalize().to_hex().as_str(),
        "extension":{"profile":ext::PROFILE,"checker":extension.as_str()}})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Anchor {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    extension_pin: Name,
    slots: Positions,
    pivot: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Packet {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    anchor_blake3: Name,
    approval: Name,
    extension: Object<Evidence>,
    bindings: Rows<[usize; 8], 128>,
}

fn binding(&[i, j, a, b, l, r, u, v]: &[usize; 8]) -> anchor::Binding {
    anchor::Binding {
        positions: [i, j],
        mask_ranks: [a, b],
        image: path::Image {
            left: Span { start: l, end: r },
            right: Span { start: u, end: v },
        },
    }
}

pub(super) fn fail_anchor(out: &mut Value, error: anchor::Error) {
    use anchor::Error as A;
    let reason = match error {
        A::Extension(e) => return fail(out, e),
        A::Approval => "approval_mismatch",
        A::Limit => "resource_exhausted",
        A::Slots => "invalid_slots",
        A::Pivot => "invalid_pivot",
        A::Missing(slot) => {
            out["site"] = json!({"slot":slot});
            "missing_binding"
        }
        A::Extra(slot) => {
            out["site"] = json!({"slot":slot});
            "extra_binding"
        }
        A::Unselected { slot, side } => {
            out["site"] = json!({"slot":slot,"side":side});
            "unselected_slot"
        }
        A::Position { slot, side } => {
            out["site"] = json!({"slot":slot,"side":side});
            "position_mismatch"
        }
        A::Rank { slot, side } => {
            out["site"] = json!({"slot":slot,"side":side});
            "rank_mismatch"
        }
        A::Span { slot, side } => {
            out["site"] = json!({"slot":slot,"side":side});
            "span_mismatch"
        }
    };
    out["reason"] = json!(reason);
}

enum Token {
    Literal(Name),
    Variable(usize),
}
impl<'de> Deserialize<'de> for Token {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Scalar;
        impl Visitor<'_> for Scalar {
            type Value = Token;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("word or unsigned first site")
            }
            fn visit_str<E: de::Error>(self, s: &str) -> std::result::Result<Token, E> {
                Ok(Token::Literal(s.into()))
            }
            fn visit_u64<E: de::Error>(self, n: u64) -> std::result::Result<Token, E> {
                usize::try_from(n).map(Token::Variable).map_err(E::custom)
            }
        }
        d.deserialize_any(Scalar)
    }
}

type Positions = Rows<usize, 128>;
type Counts = Rows<(Name, usize, usize), 128>;
type Bound = (Rows<[usize; 4], 128>, Option<[usize; 2]>);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    budget: usize,
    axes: [(Name, Name); 2],
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Scope {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    plan_blake3: Name,
    masks: [Positions; 2],
    counts: [Counts; 2],
    embedding: Positions,
    projected: Positions,
    pattern: Rows<Token, 128>,
    expanded: Rows<Token, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    root: Name,
    approval: Name,
    extrema: [Bound; 2],
}

pub(super) fn file(path: &OsStr, pin: &str) -> Result<Box<[u8]>> {
    hash(pin)?;
    let mut actual = None;
    let bytes = frame(File::open(path).map_err(|_| Reject::Io)?, &mut actual)?;
    if actual.as_deref() != Some(pin) {
        return Err(Reject::ApprovalMismatch);
    }
    Ok(bytes.into_boxed_slice())
}

pub(super) fn header(out: &Value, profile: &str, checker: &str, closed: bool) -> Result<()> {
    if out["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if out["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    if !closed {
        return Err(Reject::Incomplete);
    }
    Ok(())
}

fn counts(rows: &Counts) -> Result<Box<[scope::Count<'_>]>> {
    Ok(rows
        .get()?
        .iter()
        .map(|(w, t, s)| scope::Count {
            word: w,
            total: *t,
            selected: *s,
        })
        .collect())
}
fn pattern(rows: &Rows<Token, 128>) -> Result<Box<[Atom<'_>]>> {
    let mut bytes = 0;
    rows.get()?
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            Token::Literal(w) => {
                bytes += w.len();
                if bytes > 4096 {
                    return Err(Reject::ResourceExhausted);
                }
                if w.is_empty() || !w.bytes().all(|c| c.is_ascii_alphabetic()) {
                    return Err(Reject::Unsupported);
                }
                Ok(Atom::Literal(w))
            }
            Token::Variable(k) if *k <= i => Ok(Atom::Variable(*k)),
            _ => Err(Reject::InvalidScope),
        })
        .collect()
}
fn images(b: &Bound) -> Result<Box<[path::Image]>> {
    Ok(b.0
        .get()?
        .iter()
        .map(|&[a, b, c, d]| path::Image {
            left: Span { start: a, end: b },
            right: Span { start: c, end: d },
        })
        .collect())
}
fn witness<'a>(b: &Bound, images: &'a [path::Image]) -> path::Witness<'a> {
    match b.1 {
        None => path::Witness::Full(images),
        Some([start, end]) => path::Witness::Blocked {
            path: images,
            at: Span { start, end },
        },
    }
}

fn fail(out: &mut Value, e: Error) {
    use path::Failure as F;
    let reason = match e {
        Error::Relation(relation::Error::Plan(F::Limit)) | Error::Limit => "resource_exhausted",
        Error::Relation(relation::Error::Plan(F::Unsupported)) => "unsupported",
        Error::Relation(relation::Error::Shape) => "unsupported_shape",
        Error::Open | Error::Relation(relation::Error::Plan(F::Incomplete)) => "incomplete",
        Error::Relation(relation::Error::Scope(scope::Error::Multiplicity { side, group })) => {
            out["site"] = json!({"side":side,"group":group});
            "multiplicity_mismatch"
        }
        Error::Relation(relation::Error::Scope(scope::Error::Inventory(i))) => {
            out["site"] = json!({"side":i});
            "inventory_mismatch"
        }
        Error::Relation(relation::Error::Scope(scope::Error::Mask(i))) => {
            out["site"] = json!({"side":i});
            "mask_mismatch"
        }
        Error::Relation(_) => "relation_mismatch",
        Error::Replay(slots::Failure::Replay(_, F::Budget)) => "budget_exhausted",
        Error::Replay(slots::Failure::Replay(_, F::Incomplete)) => "incomplete",
        Error::Replay(slots::Failure::Replay(_, F::Mismatch(path::Direction::Earliest))) => {
            "earliest_mismatch"
        }
        Error::Replay(slots::Failure::Replay(_, F::Mismatch(path::Direction::Latest))) => {
            "latest_mismatch"
        }
        Error::Replay(_) => "slot_mismatch",
        Error::Approval => "approval_mismatch",
        Error::Length => "length_mismatch",
        Error::NoEmbedding => "no_embedding",
        Error::Ambiguous => "ambiguous",
        Error::Alias { inserted, retained } => {
            out["site"] = json!({"inserted":inserted,"retained":retained});
            "inserted_alias"
        }
        Error::Equality { first, second } => {
            out["site"] = json!({"first":first,"second":second});
            "equality_mismatch"
        }
        Error::Address(i) => {
            out["site"] = json!({"left":i});
            "address_mismatch"
        }
        Error::Insertion(j) => {
            out["site"] = json!({"right":j});
            "insertion_mismatch"
        }
        Error::Pattern(i) => {
            out["site"] = json!({"left":i});
            "pattern_mismatch"
        }
        Error::Expanded(j) => {
            out["site"] = json!({"right":j});
            "expanded_mismatch"
        }
        Error::Projection(i) => {
            out["site"] = json!({"rank":i});
            "projection_mismatch"
        }
    };
    out["reason"] = json!(reason);
}

#[derive(Clone, Copy)]
pub(super) struct Admission<'a> {
    pub prior: ext::Approval<'a>,
    pub selection: anchor::Approval<'a>,
    pub pin: [u8; 32],
    pub hp: &'a str,
    pub plan: path::Plan<'a>,
    pub prepared: &'a relation::Prepared<'a>,
    plan_bytes: &'a [u8],
    scope_bytes: &'a [u8],
    scopes: [scope::Scope<'a>; 2],
}

pub(super) fn with_registration(
    args: &[OsString],
    version: &Value,
    out: &mut Value,
    finish: impl FnOnce(Admission<'_>, &mut Value) -> Result<()>,
) -> Result<()> {
    if args.len() < 7 {
        return Err(Reject::Malformed);
    }
    out["stage"] = json!("plan");
    let pp = args[2].to_str().ok_or(Reject::Malformed)?;
    let plan_bytes = file(&args[1], pp)?;
    let Object(p): Object<Plan> =
        serde_json::from_slice(&plan_bytes).map_err(|_| Reject::Malformed)?;
    header(&version["extension"], &p.profile, &p.checker, p.closed)?;
    out["stage"] = json!("scope");
    let sp = args[4].to_str().ok_or(Reject::Malformed)?;
    let scope_bytes = file(&args[3], sp)?;
    if plan_bytes.len() + scope_bytes.len() > MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    let Object(s): Object<Scope> =
        serde_json::from_slice(&scope_bytes).map_err(|_| Reject::Malformed)?;
    header(&version["extension"], &s.profile, &s.checker, s.closed)?;
    if s.id != p.id || s.plan_blake3.as_ref() != pp {
        return Err(Reject::InputMismatch);
    }
    let axes = p
        .axes
        .each_ref()
        .map(|(owner, text)| path::Sequence { owner, text });
    let masks = [s.masks[0].get()?, s.masks[1].get()?];
    let ca = counts(&s.counts[0])?;
    let cb = counts(&s.counts[1])?;
    let scopes = [
        scope::Scope {
            mask: masks[0],
            counts: &ca,
            closed: true,
        },
        scope::Scope {
            mask: masks[1],
            counts: &cb,
            closed: true,
        },
    ];
    let prepared = match relation::prepare(axes, scopes) {
        Ok(r) => r,
        Err(e) => {
            fail(out, Error::Relation(e));
            return Ok(());
        }
    };
    let r = prepared.relation();
    let slot = slots::Slot {
        id: p.id,
        ppin: hash(pp)?,
        spin: hash(sp)?,
        root: r.root,
        budget: p.budget,
        masks,
    };
    let short = pattern(&s.pattern)?;
    let long = pattern(&s.expanded)?;
    let prior = ext::Approval {
        slot,
        closed: true,
        embedding: s.embedding.get()?,
        projected: s.projected.get()?,
        pattern: &short,
        expanded: &long,
    };
    if prior.embedding.len() != r.cells.len() / r.columns
        || short.len() != prior.embedding.len()
        || long.len() != r.columns
        || prior.projected.len() != masks[0].len()
    {
        fail(out, Error::Length);
        return Ok(());
    }
    for (i, &j) in prior.embedding.iter().enumerate() {
        if j >= r.columns || (i > 0 && j <= prior.embedding[i - 1]) {
            fail(out, Error::Address(i));
            return Ok(());
        }
    }
    for (k, &i) in masks[0].iter().enumerate() {
        if prior.projected[k] != prior.embedding[i] {
            fail(out, Error::Projection(k));
            return Ok(());
        }
    }

    out["stage"] = json!("anchor");
    let hp = args[6].to_str().ok_or(Reject::Malformed)?;
    let raw = file(&args[5], hp)?;
    let Object(a): Object<Anchor> = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    header(version, &a.profile, &a.checker, a.closed)?;
    if a.id != p.id {
        return Err(Reject::InputMismatch);
    }
    let xpin = prior.pin().map_err(|_| Reject::ResourceExhausted)?;
    if hash(&a.extension_pin)? != xpin {
        return Err(Reject::ApprovalMismatch);
    }
    let selection = anchor::Approval {
        extension_pin: xpin,
        slots: a.slots.get()?,
        pivot: a.pivot,
    };
    let pin = match selection.pin() {
        Ok(pin) => pin,
        Err(err) => {
            fail_anchor(out, err);
            return Ok(());
        }
    };
    for (slot, &i) in selection.slots.iter().enumerate() {
        let Ok(rank) = masks[0].binary_search(&i) else {
            fail_anchor(out, anchor::Error::Unselected { slot, side: 0 });
            return Ok(());
        };
        if masks[1].binary_search(&prior.projected[rank]).is_err() {
            fail_anchor(out, anchor::Error::Unselected { slot, side: 1 });
            return Ok(());
        }
    }
    let plan = prepared.plan();

    finish(
        Admission {
            prior,
            selection,
            pin,
            hp,
            plan,
            prepared: &prepared,
            plan_bytes: &plan_bytes,
            scope_bytes: &scope_bytes,
            scopes,
        },
        out,
    )
}

impl Admission<'_> {
    pub fn describe(self, out: &mut Value) {
        let slot = self.prior.slot;
        let hex = |p| blake3::Hash::from_bytes(p).to_hex();
        out["root"] = json!(hex(slot.root).as_str());
        out["approval"] = json!(hex(self.pin).as_str());
        out["extension_pin"] = json!(hex(self.selection.extension_pin).as_str());
        out["files"] = json!([hex(slot.ppin).as_str(), hex(slot.spin).as_str(), self.hp]);
        out["id"] = json!(slot.id);
    }

    // All borrows are confined to the immutable admission and this packet.
    // No check result from a different file or earlier process can enter.
    pub fn with_packet(
        self,
        version: &Value,
        packet: Packet,
        finish: impl FnOnce(slots::Submission<'_>, anchor::Evidence<'_>) -> Result<()>,
    ) -> Result<()> {
        let slot = self.prior.slot;
        let approval = blake3::Hash::from_bytes(self.pin).to_hex();
        let root = blake3::Hash::from_bytes(slot.root).to_hex();
        let xpin = blake3::Hash::from_bytes(self.selection.extension_pin).to_hex();
        header(version, &packet.profile, &packet.checker, packet.closed)?;
        if packet.id != slot.id
            || packet.approval.as_ref() != approval.as_str()
            || packet.anchor_blake3.as_ref() != self.hp
        {
            return Err(Reject::InputMismatch);
        }
        let Object(e) = packet.extension;
        header(&version["extension"], &e.profile, &e.checker, e.closed)?;
        if e.id != slot.id
            || e.approval.as_ref() != xpin.as_str()
            || e.root.as_ref() != root.as_str()
        {
            return Err(Reject::InputMismatch);
        }
        let lo = images(&e.extrema[0])?;
        let hi = images(&e.extrema[1])?;
        let evidence = path::Evidence {
            pin: slot.root,
            earliest: witness(&e.extrema[0], &lo),
            latest: witness(&e.extrema[1], &hi),
        };

        let item = slots::Submission {
            id: slot.id,
            plan_bytes: self.plan_bytes,
            scope_bytes: self.scope_bytes,
            plan: self.plan,
            scopes: self.scopes,
            evidence,
        };
        let bindings = packet
            .bindings
            .get()?
            .iter()
            .map(binding)
            .collect::<Box<[_]>>();
        let claims = anchor::Evidence {
            pin: self.pin,
            bindings: &bindings,
        };
        finish(item, claims)
    }
}

pub(super) fn output(out: &Value, rc: u8) -> std::process::ExitCode {
    use std::{
        io::{self, Write},
        process::ExitCode,
    };
    let mut w = io::stdout().lock();
    if serde_json::to_writer(&mut w, out).is_err()
        || w.write_all(b"\n").is_err()
        || w.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
