//! Bounded, deterministic lexical binding environments for semantic carriers.
use crate::error::{VbcError, VbcResult};
use serde::{Deserialize, Serialize};
use verum_common::{Heap, List, Map, OrderedMap, Set, Text};

pub(crate) type Bindings = OrderedMap<Text, OrderedMap<Text, Option<Text>>>;
pub(crate) const MAX_BYTES: usize = 4 * 1024 * 1024;
const PLAIN_THRESHOLD: usize = 64 * 1024;
type Plain<T> = List<(T, List<(T, Option<T>)>)>;

// A reference denotes exactly one pair, never a row or another reference.
// Limit both the number of replayed entries and their total UTF-8 bytes
// independently of the 4 MiB wire limit. A small dictionary alone bounds neither.
const MAX_REPLAY_ENTRIES: usize = 1 << 19;
const MAX_REPLAY_TEXT: usize = 16 * 1024 * 1024;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Indexed<T, Entry> {
    entries: List<Entry>,
    scopes: List<(T, List<u32>)>,
}

type Spelling = (Heap<str>, Option<Heap<str>>);

// Keep the wire pair exact. Only the local decoder can supply a use count.
// Fixed-length strings leave room for the counter in less space than two
// growable Texts. The uniqueness set borrows the spelling, never the count.
#[derive(Deserialize)]
#[serde(from = "Spelling")]
struct Slot {
    spelling: Spelling,
    remaining: std::cell::Cell<u32>,
}

impl From<Spelling> for Slot {
    fn from(spelling: Spelling) -> Self {
        Self {
            spelling,
            remaining: std::cell::Cell::new(0),
        }
    }
}

impl Slot {
    fn materialize(&mut self) -> (Text, Option<Text>) {
        let remaining = self.remaining.get_mut();
        *remaining -= 1;
        if *remaining == 0 {
            let (name, target) = std::mem::take(&mut self.spelling);
            (
                name.into_string().into(),
                target.map(|s| s.into_string().into()),
            )
        } else {
            (
                Text::from(self.spelling.0.as_ref()),
                self.spelling.1.as_deref().map(Text::from),
            )
        }
    }
}

const _: () = assert!(MAX_REPLAY_ENTRIES <= u32::MAX as usize);
const _: () = assert!(std::mem::size_of::<Slot>() < std::mem::size_of::<(Text, Option<Text>)>());

/// An empty key denotes the anonymous root only when a retained declaration
/// explicitly selects that owner. A missing origin remains a legacy module fallback.
pub(crate) fn validate_module(module: &crate::module::VbcModule) -> Result<(), Text> {
    for (owner, names) in &module.declaration_type_bindings {
        if verum_common::qualified_name::has_empty_module_segment(owner) {
            return Err("malformed declaration owner".into());
        }
        if names
            .iter()
            .any(|(name, target)| name.is_empty() || target.as_ref().is_some_and(Text::is_empty))
        {
            return Err("empty binding name or target".into());
        }
    }
    if !module.declaration_type_bindings.contains_key(&Text::new()) {
        return Ok(());
    }
    let mut has_source = false;
    for ty in &module.types {
        has_source |= crate::module::declaration_type_scope_owners(ty, &module.name, |id| {
            module.strings.get(id)
        })?
        .contains(&Text::new());
    }
    for function in module
        .functions
        .iter()
        .filter(|f| f.source_signature.is_some())
    {
        has_source |=
            crate::module::declaration_origin(&module.name, function.origin_module, |id| {
                module.strings.get(id)
            })?
            .is_empty();
    }
    if !has_source {
        return Err("empty declaration owner has no explicit anonymous source declaration".into());
    }
    Ok(())
}

#[derive(Default)]
struct Replay {
    entries: usize,
    text: usize,
}

impl Replay {
    fn charge(&mut self, name: &str, target: Option<&str>) -> Result<(), &'static str> {
        self.entries += 1;
        self.text = self
            .text
            .saturating_add(name.len())
            .saturating_add(target.map_or(0, str::len));
        if self.entries > MAX_REPLAY_ENTRIES || self.text > MAX_REPLAY_TEXT {
            return Err("expansion budget exceeded");
        }
        Ok(())
    }
}

// Stop at the wire limit even when JSON escaping expands a string.
#[derive(Default)]
struct Payload(List<u8>);

impl std::io::Write for Payload {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        if data.len() > MAX_BYTES - self.0.len() {
            return Err(std::io::ErrorKind::FileTooLarge.into());
        }
        self.0.extend_from_slice(data);
        Ok(data.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn bounded_json(value: &impl Serialize) -> VbcResult<Option<List<u8>>> {
    let mut payload = Payload::default();
    match serde_json::to_writer(&mut payload, value) {
        Ok(()) => Ok(Some(payload.0)),
        Err(error) if error.io_error_kind() == Some(std::io::ErrorKind::FileTooLarge) => Ok(None),
        Err(error) => Err(VbcError::Serialization(format!(
            "declaration type bindings: {error}"
        ))),
    }
}

pub(crate) fn encode(bindings: &Bindings) -> VbcResult<List<u8>> {
    let mut work = Replay::default();
    let invalid =
        |reason: &str| VbcError::Serialization(format!("declaration type bindings: {reason}"));
    for (owner, names) in bindings {
        work.charge(owner, None).map_err(invalid)?;
        for (name, target) in names {
            work.charge(name, target.as_deref()).map_err(invalid)?;
        }
    }

    // Small tables stay byte-for-byte identical. The unescaped text alone
    // can rule out a plain record before building any temporary rows.
    let plain = if work.text <= MAX_BYTES {
        let wire: Plain<&str> = bindings
            .iter()
            .map(|(owner, names)| {
                (
                    owner.as_str(),
                    names
                        .iter()
                        .map(|(name, target)| (name.as_str(), target.as_deref()))
                        .collect(),
                )
            })
            .collect();
        bounded_json(&wire)?
    } else {
        None
    };
    let plain = match plain {
        Some(data) if data.len() <= PLAIN_THRESHOLD => return Ok(data),
        other => other,
    };

    // Both maps are ordered. Assign indices in first-use order without
    // depending on hash-map iteration. A blocked name (None) is a real entry.
    let mut ids = Map::new();
    let mut indexed = Indexed {
        entries: List::new(),
        scopes: List::new(),
    };
    for (owner, names) in bindings {
        let mut refs = List::with_capacity(names.len());
        for (name, target) in names {
            let pair = (name.as_str(), target.as_deref());
            let id = ids.entry(pair).or_insert_with(|| {
                let id = indexed.entries.len() as u32;
                indexed.entries.push(pair);
                id
            });
            refs.push(*id);
        }
        indexed.scopes.push((owner.as_str(), refs));
    }
    let compact = bounded_json(&indexed)?;
    plain
        .into_iter()
        .chain(compact)
        .min_by_key(List::len)
        .ok_or_else(|| {
            VbcError::Serialization("declaration type bindings exceed byte budget".into())
        })
}

fn invalid(message: &str) -> VbcError {
    VbcError::Deserialization(format!("declaration type bindings: {message}"))
}

// A map deserializer would silently replace an earlier owner or lexical name.
fn insert_scope(
    result: &mut Bindings,
    owner: Text,
    entries: impl IntoIterator<Item = (Text, Option<Text>)>,
) -> VbcResult<()> {
    let mut names = OrderedMap::new();
    for (name, target) in entries {
        if names.insert(name, target).is_some() {
            return Err(invalid("duplicate lexical binding"));
        }
    }
    if result.insert(owner, names).is_some() {
        return Err(invalid("duplicate declaration owner"));
    }
    Ok(())
}

fn check_references(indexed: &Indexed<Text, Slot>) -> VbcResult<()> {
    // First uses form a contiguous dictionary prefix. Check uniqueness as
    // each new entry joins the prefix, without a separate dictionary walk.
    let mut unique = Set::new();
    let mut work = Replay::default();
    let admission = indexed.scopes.iter().try_for_each(|(owner, refs)| {
        work.charge(owner, None).map_err(invalid)?;
        for &id in refs {
            let id = id as usize;
            let slot = indexed
                .entries
                .get(id)
                .ok_or_else(|| invalid("invalid dictionary reference"))?;
            if id > unique.len() {
                return Err(invalid("out-of-order dictionary reference"));
            }
            if id == unique.len() && !unique.insert(&slot.spelling) {
                return Err(invalid("duplicate dictionary entry"));
            }
            work.charge(&slot.spelling.0, slot.spelling.1.as_deref())
                .map_err(invalid)?;
            slot.remaining.set(slot.remaining.get() + 1);
        }
        Ok(())
    });
    // On malformed input a duplicate anywhere in the dictionary still
    // takes precedence over a reference error. A valid input has no tail.
    let used = unique.len();
    for slot in &indexed.entries.as_slice()[used..] {
        if !unique.insert(&slot.spelling) {
            return Err(invalid("duplicate dictionary entry"));
        }
    }
    admission?;
    if used != indexed.entries.len() {
        return Err(invalid("unreferenced dictionary entry"));
    }
    Ok(())
}

fn decode_indexed(mut indexed: Indexed<Text, Slot>) -> VbcResult<Bindings> {
    check_references(&indexed)?;
    let mut result = Bindings::new();
    for (owner, refs) in indexed.scopes {
        // Keep expansion after complete admission, even for a late bad ID.
        let entries = refs
            .into_iter()
            .map(|id| indexed.entries[id as usize].materialize());
        insert_scope(&mut result, owner, entries)?;
    }
    Ok(result)
}

pub(crate) fn decode(bytes: &[u8], minor: u16) -> VbcResult<Bindings> {
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte budget exceeded"));
    }
    if bytes.first() == Some(&b'{') {
        if minor < crate::format::INDEXED_BINDINGS_VERSION {
            return Err(invalid("indexed bindings require VBC 2.144 or newer"));
        }
        let indexed = serde_json::from_slice(bytes).map_err(|error| invalid(&error.to_string()))?;
        return decode_indexed(indexed);
    }

    let wire: Plain<Text> =
        serde_json::from_slice(bytes).map_err(|error| invalid(&error.to_string()))?;
    let mut result = Bindings::new();
    for (owner, entries) in wire {
        insert_scope(&mut result, owner, entries)?;
    }
    Ok(result)
}
