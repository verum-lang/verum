//! One pre-ACK admission per selected forecast. All six byte strings are
//! fixed independently. This is neither a callback nor an execution proof.
use crate::{
    admission::MAX_BYTES,
    paid_attempts as attempts, paid_domain as domain,
    paid_prior::Prediction,
    paid_provenance as provenance,
    paid_readers::Candidate,
    paid_suffix::{self as suffix, Span},
};
use serde::{
    Deserialize, Deserializer,
    de::{self, DeserializeOwned, MapAccess, SeqAccess, Visitor, value::MapAccessDeserializer},
};
use sha2::{Digest, Sha256};
use std::{fmt, marker::PhantomData, ops::Deref};

/// Expected identities come from the independent consumer, never the submitted registry.
pub struct Checkers<'a> {
    pub admission: &'a str,
    pub domain: &'a str,
    pub provenance: &'a str,
    pub attempts: &'a str,
}

pub const PROFILE: &str = "verum-paid-admission/1";
const WIDTH: usize = 128;
const SAFE: u64 = (1u64 << 53) - 1;

#[derive(Clone, Copy)]
pub struct Inputs<'a> {
    pub request: &'a [u8],
    pub d: &'a [u8],
    pub p: &'a [u8],
    pub rules: &'a [u8],
    pub registry: &'a [u8],
    pub attempts: &'a [u8],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pins {
    pub request_sha256: [u8; 32],
    pub d_blake3: [u8; 32],
    pub p_blake3: [u8; 32],
    pub rules_blake3: [u8; 32],
    pub registry_blake3: [u8; 32],
    pub attempts_blake3: [u8; 32],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Limit,
    Malformed,
    Unsupported,
    Open,
    Exhausted,
    Profile,
    Checker,
    RequestPin,
    DomainPin,
    PriorPin,
    RulesPin,
    RegistryPin,
    AttemptsPin,
    DomainMismatch,
    RulesMismatch,
    Context,
    Frame,
    Price,
    Publication,
    Target(usize),
    Attempt(usize),
    Inventory(attempts::Failure),
    Origin(provenance::Failure),
}
use Failure::*;
type Result<T> = std::result::Result<T, Failure>;

/// For the independent registrar. The consumer must obtain the approval
/// outside the submission rather than pinning a candidate as it arrives.
pub fn pins(x: Inputs<'_>) -> Result<Pins> {
    if [x.request, x.d, x.p, x.rules, x.registry, x.attempts]
        .iter()
        .any(|s| s.len() > MAX_BYTES)
    {
        return Err(Limit);
    }
    Ok(Pins {
        request_sha256: Sha256::digest(x.request).into(),
        d_blake3: blake3::hash(x.d).into(),
        p_blake3: blake3::hash(x.p).into(),
        rules_blake3: blake3::hash(x.rules).into(),
        registry_blake3: blake3::hash(x.registry).into(),
        attempts_blake3: blake3::hash(x.attempts).into(),
    })
}

fn receipt(p: Pins) -> [u8; 32] {
    // Exactly six ordered fixed-width fields under a versioned context.
    let mut h = blake3::Hasher::new_derive_key(PROFILE);
    for x in [
        p.request_sha256,
        p.d_blake3,
        p.p_blake3,
        p.rules_blake3,
        p.registry_blake3,
        p.attempts_blake3,
    ] {
        h.update(&x);
    }
    h.finalize().into()
}

// Require actual maps at every depth. Passing the original map to the derive
// retains duplicate-field errors, including keys with JSON escape sequences.
#[derive(Debug, PartialEq, Eq)]
struct Obj<T>(T);
impl<T> Deref for Obj<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
impl<'de, T: Deserialize<'de>> Deserialize<'de> for Obj<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct V<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for V<T> {
            type Value = Obj<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("object")
            }
            fn visit_map<A: MapAccess<'de>>(
                self,
                a: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                T::deserialize(MapAccessDeserializer::new(a)).map(Obj)
            }
        }
        d.deserialize_map(V(PhantomData))
    }
}
#[derive(Debug, PartialEq, Eq)]
struct Rows<T>(Box<[Obj<T>]>);
impl<T> Deref for Rows<T> {
    type Target = [Obj<T>];
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl<'de, T: Deserialize<'de>> Deserialize<'de> for Rows<T> {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct V<T>(PhantomData<T>);
        impl<'de, T: Deserialize<'de>> Visitor<'de> for V<T> {
            type Value = Rows<T>;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("bounded array")
            }
            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut a: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let entries = std::iter::from_fn(|| a.next_element::<Obj<T>>().transpose())
                    .take(WIDTH + 1)
                    .collect::<std::result::Result<Box<[_]>, _>>()?;
                if entries.len() > WIDTH {
                    return Err(de::Error::custom("admission_limit"));
                }
                Ok(Rows(entries))
            }
        }
        d.deserialize_seq(V(PhantomData))
    }
}
fn decode<T: DeserializeOwned>(b: &[u8]) -> Result<T> {
    serde_json::from_slice::<Obj<T>>(b)
        .map(|v| v.0)
        .map_err(|e| {
            if e.to_string().starts_with("admission_limit ") {
                Limit
            } else {
                Malformed
            }
        })
}
type Text = Box<str>;
macro_rules! record{
    ($name:ident{$($field:ident:$ty:ty),* $(,)?})=>{
        #[derive(Deserialize,Debug,PartialEq,Eq)]
        #[serde(deny_unknown_fields)]
        struct $name{$($field:$ty),*}
    }
}
record!(Lesson {
    owner: Text,
    text: Text
});
record!(TargetRow {
    owner: Text,
    text: Text,
    question: Text
});
record!(Offer {
    id: Text,
    owner: Text,
    text: Text,
    question: Text,
    cost: u64,
    available: bool
});
record!(Session{offers:Rows<Offer>,budget:u64,journal:[();0]});
record!(Template {
    before: Text,
    after: Text
});
#[derive(Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Declared {
    probe: Text,
    owner: Text,
    prefix: Text,
    #[serde(rename = "questionStart")]
    question_start: usize,
    expected: Obj<Template>,
    tail: Text,
}
record!(Request{history:Rows<Lesson>,target:Obj<TargetRow>,session:Obj<Session>,synthesize:bool,frames:Rows<Declared>});
record!(ContextRow {
    owner: Text,
    probe: Text,
    pin: Text,
    fact: Text,
    question: Text,
    question_start: usize,
    synthesize: bool
});
record!(Site {
    start: usize,
    end: usize
});
record!(CopySite{address:Obj<Site>,signal:Text});
record!(PredictionRow {
    id: Text,
    signal: Text
});
record!(Witness{id:Text,sites:Rows<Site>});
record!(Program {
    id: Text,
    cue: Text,
    rule_json: Text
});
record!(Domain{
    profile:Text,checker:Text,context:Obj<ContextRow>,prefix_end:usize,
    expected:Obj<Template>,copies:Rows<CopySite>,predictions:Rows<PredictionRow>,support:Rows<Witness>,
});
record!(Rules{
    profile:Text,checker:Text,context:Obj<ContextRow>,prefix_end:usize,
    expected:Obj<Template>,copies:Rows<CopySite>,predictions:Rows<PredictionRow>,programs:Rows<Program>,
});
record!(Run {
    sender: Text,
    instance: Text
});
// Exact P accepted by paid-attempts --freeze. No receipt, event or delivery.
record!(AttemptRow { key: Text,cost:u64,context:Obj<ContextRow> });
record!(InventoryFile {profile:Text,checker:Text,run:Obj<Run>,attempts:Rows<AttemptRow>});
record!(TargetPrediction {
    world: Text,
    observation: Text,
    decision: Text
});
record!(Published{session:Text,pin:Text,probe:Text,cost:u64,predictions:Rows<TargetPrediction>});
record!(Registry{profile:Text,checker:Text,domain_checker:Text,provenance_checker:Text,attempts_checker:Text,status:Text,publication:Obj<Published>});

impl ContextRow {
    fn fields(&self) -> suffix::Context<'_> {
        suffix::Context {
            owner: &self.owner,
            probe: &self.probe,
            pin: &self.pin,
            fact: &self.fact,
            question: &self.question,
            question_start: self.question_start,
            synthesize: self.synthesize,
        }
    }
}
impl Site {
    fn span(&self) -> Span {
        Span {
            start: self.start,
            end: self.end,
        }
    }
}
fn hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b,b'0'..=b'9'|b'a'..=b'f'))
}

// D and P are independently pinned copies of the domain and provenance
// declarations. RULES is independent of all supplied support locations.
fn join(d: &Domain, p: &Domain, r: &Rules, g: &Registry) -> Result<()> {
    if d.profile.as_ref() != domain::PROFILE
        || p.profile.as_ref() != provenance::PROFILE
        || r.profile.as_ref() != provenance::PROFILE
    {
        return Err(Profile);
    }
    if !hex(&g.domain_checker)
        || !hex(&g.provenance_checker)
        || d.checker != g.domain_checker
        || p.checker != g.provenance_checker
        || r.checker != g.provenance_checker
    {
        return Err(Checker);
    }
    if d.context != p.context
        || d.expected != p.expected
        || d.prefix_end != p.prefix_end
        || d.copies != p.copies
        || d.predictions != p.predictions
        || d.support != p.support
    {
        return Err(DomainMismatch);
    }
    if d.context != r.context
        || d.expected != r.expected
        || d.prefix_end != r.prefix_end
        || d.copies != r.copies
        || d.predictions != r.predictions
        || d.predictions.len() != r.programs.len()
    {
        return Err(RulesMismatch);
    }
    Ok(())
}
fn origin(d: &Domain, r: &Rules) -> Result<()> {
    let copies = d
        .copies
        .iter()
        .map(|c| Candidate {
            address: c.address.span(),
            signal: &c.signal,
        })
        .collect::<Box<[_]>>();
    let predictions = d
        .predictions
        .iter()
        .map(|p| Prediction {
            id: &p.id,
            signal: &p.signal,
        })
        .collect::<Box<[_]>>();
    let programs = r
        .programs
        .iter()
        .map(|p| provenance::Program {
            id: &p.id,
            cue: &p.cue,
            rule_json: &p.rule_json,
        })
        .collect::<Box<[_]>>();
    let sites = d
        .support
        .iter()
        .map(|s| s.sites.iter().map(|w| w.span()).collect::<Box<[_]>>())
        .collect::<Box<[_]>>();
    let support = d
        .support
        .iter()
        .zip(sites.iter())
        .map(|(w, s)| domain::Support {
            id: &w.id,
            sites: s,
        })
        .collect::<Box<[_]>>();
    let plan = provenance::Plan {
        context: d.context.fields(),
        prefix_end: d.prefix_end,
        expected: suffix::Frame {
            before: &d.expected.before,
            after: &d.expected.after,
        },
        copies: &copies,
        predictions: &predictions,
        programs: &programs,
    };
    provenance::verify(plan, &support)
        .map(|_| ())
        .map_err(Origin)
}

fn publication(d: &Domain, r: &Rules, g: &Registry) -> Result<()> {
    let a = &g.publication;
    if !hex(&a.session)
        || a.pin != d.context.pin
        || a.probe != d.context.probe
        || a.predictions.len() != d.predictions.len()
    {
        return Err(Publication);
    }
    let mut previous: Option<[u64; 3]> = None;
    for (i, (row, forecast)) in a.predictions.iter().zip(d.predictions.iter()).enumerate() {
        if row.world != forecast.id
            || row.observation != forecast.signal
            || row.decision.trim().is_empty()
        {
            return Err(Target(i));
        }
        // GST world IDs enumerate family, program and target path. Different
        // paths of one program may have different physical target decisions
        // while sharing the same reached source in the selected offer.
        let address: [u64; 3] = serde_json::from_str(&row.world).map_err(|_| Target(i))?;
        if address.iter().any(|n| *n > SAFE)
            || serde_json::to_vec(&address).map_err(|_| Target(i))? != row.world.as_bytes()
            || previous.is_some_and(|old| old >= address)
        {
            return Err(Target(i));
        }
        if let Some([family, _, _]) = previous
            && family == address[0]
            && r.programs[i - 1].cue != r.programs[i].cue
        {
            return Err(Target(i));
        }
        if let Some([family, program, path]) = previous
            && [family, program] == [address[0], address[1]]
        {
            let old = &r.programs[i - 1];
            let new = &r.programs[i];
            if address[2] != path + 1
                || old.cue != new.cue
                || old.rule_json != new.rule_json
                || d.support[i - 1].sites != d.support[i].sites
            {
                return Err(Target(i));
            }
        } else if address[2] != 0 {
            return Err(Target(i));
        }
        previous = Some(address);
    }
    Ok(())
}

fn request(x: &Request, d: &Domain, g: &Registry) -> Result<usize> {
    let session = &x.session;
    let context = &d.context;
    if x.synthesize != context.synthesize
        || session.offers.is_empty()
        || session.offers.len() != x.frames.len()
    {
        return Err(Context);
    }
    if session.budget > SAFE {
        return Err(Price);
    }
    let mut selected = None;
    for (i, (offer, f)) in session.offers.iter().zip(x.frames.iter()).enumerate() {
        if offer.id.trim().is_empty()
            || offer.owner.trim().is_empty()
            || session.offers[..i].iter().any(|o| o.id == offer.id)
            || f.probe != offer.id
            || f.owner != offer.owner
            || f.question_start != offer.text.encode_utf16().count() + 1
            || f.prefix
                .strip_prefix(offer.text.as_ref())
                .and_then(|s| s.strip_prefix(' '))
                != Some(offer.question.as_ref())
        {
            return Err(Context);
        }
        if !matches!(f.tail.as_ref(), "exact" | "optional_ascii_space")
            || f.expected.after.as_ref() != "."
            || !(f.expected.before.is_empty()
                || f.expected
                    .before
                    .strip_suffix(". ")
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphabetic())))
        {
            return Err(Unsupported);
        }
        if !(1..=SAFE).contains(&offer.cost) {
            return Err(Price);
        }
        if offer.id == context.probe {
            if offer.owner != context.owner
                || offer.text != context.fact
                || offer.question != context.question
                || f.question_start != context.question_start
                || !offer.available
            {
                return Err(Context);
            }
            if f.expected != d.expected {
                return Err(Frame);
            }
            if g.publication.cost != offer.cost || offer.cost > session.budget {
                return Err(Price);
            }
            selected = Some(i);
        }
    }
    selected.ok_or(Context)
}
fn roster(g: &Registry, d: &Domain, inventory: &InventoryFile) -> Result<()> {
    if inventory.profile.as_ref() != attempts::PROFILE {
        return Err(Profile);
    }
    if !hex(&g.attempts_checker) || g.attempts_checker != inventory.checker {
        return Err(Checker);
    }
    let rows = inventory
        .attempts
        .iter()
        .enumerate()
        .map(|(i, a)| {
            if a.context != d.context || a.cost != g.publication.cost {
                return Err(Attempt(i));
            }
            Ok(attempts::Attempt {
                key: &a.key,
                cost: a.cost,
                context: a.context.fields(),
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    attempts::freeze(
        attempts::Run {
            sender: &inventory.run.sender,
            instance: &inventory.run.instance,
        },
        &rows,
    )
    .map(|_| ())
    .map_err(Inventory)
}

#[derive(Debug)]
pub struct Frozen {
    receipt: [u8; 32],
    selected: usize,
    frame: Declared,
    registry: Registry,
    inventory: InventoryFile,
}
impl Frozen {
    pub fn receipt(&self) -> [u8; 32] {
        self.receipt
    }
    pub fn publication(&self) -> (&str, &str) {
        (
            &self.registry.publication.pin,
            &self.registry.publication.probe,
        )
    }
    pub fn selected(&self) -> usize {
        self.selected
    }
    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.inventory.attempts.iter().map(|a| a.key.as_ref())
    }
    pub fn targets(&self) -> impl Iterator<Item = (&str, &str)> {
        self.registry
            .publication
            .predictions
            .iter()
            .map(|p| (p.world.as_ref(), p.decision.as_ref()))
    }

    /// Conditional applicability only, relative to the raw UTF-16 suffix.
    /// A slot does not certify a record, delivery, payment or measurement.
    pub fn slot(&self, raw: &str) -> Result<Option<Span>> {
        if raw.len() > MAX_BYTES {
            return Err(Limit);
        }
        let start = self.frame.expected.before.len();
        let s = if self.frame.tail.as_ref() == "optional_ascii_space" {
            raw.strip_suffix(' ').unwrap_or(raw)
        } else {
            raw
        };
        let Some(word) = s
            .strip_prefix(self.frame.expected.before.as_ref())
            .and_then(|v| v.strip_suffix('.'))
        else {
            return Ok(None);
        };
        Ok(
            (!word.is_empty() && word.bytes().all(|b| b.is_ascii_alphabetic())).then_some(Span {
                start,
                end: start + word.len(),
            }),
        )
    }
}

/// Validate raw bytes before using any embedded field. A budget result is
/// never a partial admission, even with a complete-looking retained roster.
pub fn freeze(checkers: Checkers<'_>, approved: Pins, submitted: Inputs<'_>) -> Result<Frozen> {
    let p = pins(submitted)?;
    if approved.request_sha256 != p.request_sha256 {
        return Err(RequestPin);
    }
    if approved.d_blake3 != p.d_blake3 {
        return Err(DomainPin);
    }
    if approved.p_blake3 != p.p_blake3 {
        return Err(PriorPin);
    }
    if approved.rules_blake3 != p.rules_blake3 {
        return Err(RulesPin);
    }
    if approved.registry_blake3 != p.registry_blake3 {
        return Err(RegistryPin);
    }
    if approved.attempts_blake3 != p.attempts_blake3 {
        return Err(AttemptsPin);
    }
    let g: Registry = decode(submitted.registry)?;
    if !hex(&g.checker)
        || g.checker.as_ref() != checkers.admission
        || g.domain_checker.as_ref() != checkers.domain
        || g.provenance_checker.as_ref() != checkers.provenance
        || g.attempts_checker.as_ref() != checkers.attempts
    {
        return Err(Checker);
    }
    if g.profile.as_ref() != PROFILE {
        return Err(Profile);
    }
    match g.status.as_ref() {
        "complete" => {}
        "exhausted" | "budget" => return Err(Exhausted),
        "open" => return Err(Open),
        _ => return Err(Unsupported),
    }
    let x: Request = decode(submitted.request)?;
    let d: Domain = decode(submitted.d)?;
    let prior: Domain = decode(submitted.p)?;
    let r: Rules = decode(submitted.rules)?;
    join(&d, &prior, &r, &g)?;
    let selected = request(&x, &d, &g)?;
    origin(&d, &r)?;
    publication(&d, &r, &g)?;
    let inventory: InventoryFile = decode(submitted.attempts)?;
    roster(&g, &d, &inventory)?;
    let frame = x.frames.0.into_iter().nth(selected).ok_or(Frame)?.0;
    Ok(Frozen {
        receipt: receipt(approved),
        selected,
        frame,
        registry: g,
        inventory,
    })
}
