//! Bounded, deterministic lexical binding environments for semantic carriers.
use crate::error::{VbcError, VbcResult};
use serde::{Deserialize, Serialize};
use verum_common::{List, Map, OrderedMap, Set, Text};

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
struct Indexed<T> {
    entries: List<(T, Option<T>)>,
    scopes: List<(T, List<u32>)>,
}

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

fn decode_indexed(indexed: Indexed<Text>) -> VbcResult<Bindings> {
    let mut unique = Set::new();
    for pair in &indexed.entries {
        if !unique.insert(pair) {
            return Err(invalid("duplicate dictionary entry"));
        }
    }

    // Check the whole expansion before copying a single referenced string.
    let mut next = 0;
    let mut work = Replay::default();
    for (owner, refs) in &indexed.scopes {
        work.charge(owner, None).map_err(invalid)?;
        for &id in refs {
            let id = id as usize;
            let (name, target) = indexed
                .entries
                .get(id)
                .ok_or_else(|| invalid("invalid dictionary reference"))?;
            if id > next {
                return Err(invalid("out-of-order dictionary reference"));
            }
            if id == next {
                next += 1;
            }
            work.charge(name, target.as_deref()).map_err(invalid)?;
        }
    }
    if next != indexed.entries.len() {
        return Err(invalid("unreferenced dictionary entry"));
    }

    let mut result = Bindings::new();
    for (owner, refs) in indexed.scopes {
        let entries = refs
            .into_iter()
            .map(|id| indexed.entries[id as usize].clone());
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
