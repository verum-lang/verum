//! A single verified member can lend the syntax of repeated implementations
//! to the rest of an archive batch. The receiver still binds and validates
//! every local operand. No unverified source, imported descriptor, or other
//! member's indices are exposed to the receiver.

use super::VbcArchive;
use crate::VbcResult;
use crate::module::{VbcModule, declaration_origin};
use crate::types::{StringId, TypeDescriptor, TypeKind};
use verum_ast::source_implementation::AssociatedImplementationSource as Source;
use verum_common::List;

const MAX_SLOTS: usize = 2048;
const MAX_NAME_BYTES: usize = 1024;
const MAX_PROBES: usize = 8;

/// Repeated descriptors may all reference the same long string. Bound the
/// optional lookup before scanning the owner's path for malformed segments.
/// This is an index limit, not a restriction on valid declaration names.
pub(crate) fn bounded_origin<'a>(
    module: &'a str,
    origin: Option<StringId>,
    string: impl FnOnce(StringId) -> Option<&'a str>,
) -> Option<&'a str> {
    let owner = match origin {
        Some(id) => string(id)?,
        None => module,
    };
    if owner.len() > MAX_NAME_BYTES {
        return None;
    }
    declaration_origin(module, origin, |_| Some(owner)).ok()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    Protocol,
    Blanket,
    Inherent,
}

#[derive(Clone, Copy)]
struct Slot {
    digest: [u8; 32],
    // Physical ordinals in the private, immutable first module only.
    descriptor: u32,
    row: u32,
    bytes: u32,
    role: Role,
}

const _: () = assert!(size_of::<Slot>() * MAX_SLOTS <= 128 * 1024);

/// Owned, verified first member and immutable index for one batch of strict
/// archive loads. Return the first module with [Self::into_first] only after
/// the readers have finished. Cannot be supplied an arbitrary in-memory module.
pub struct ArchiveMemberBatch<'a> {
    archive: &'a VbcArchive,
    first: VbcModule,
    slots: List<Slot>,
}

impl VbcArchive {
    /// Decode the first requested member normally. No index is constructed
    /// from a failed or partially validated decode.
    pub fn begin_member_batch(&self, first: usize) -> VbcResult<ArchiveMemberBatch<'_>> {
        let first = self.load_module_by_index(first)?;
        let slots = build_index(&first);
        Ok(ArchiveMemberBatch {
            archive: self,
            first,
            slots,
        })
    }
}

fn key(kind: TypeKind, name: &str, role: Role, parts: &[&[u8]]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new();
    hash.update(&[kind as u8, role as u8]);
    hash.update(&(name.len() as u64).to_le_bytes());
    hash.update(name.as_bytes());
    for part in parts {
        hash.update(part);
    }
    *hash.finalize().as_bytes()
}

fn sources(ty: &TypeDescriptor) -> impl Iterator<Item = (Role, usize, &Source)> {
    let protocols = ty
        .protocols
        .iter()
        .enumerate()
        .filter_map(|(i, row)| Some((Role::Protocol, i, row.source_implementation.as_ref()?)));
    let blankets = ty
        .blanket_implementations
        .iter()
        .enumerate()
        .filter_map(|(i, row)| Some((Role::Blanket, i, row.source_implementation.as_ref()?)));
    let inherent = ty
        .source_inherent_implementations
        .iter()
        .enumerate()
        .map(|(i, source)| (Role::Inherent, i, source));
    protocols.chain(blankets).chain(inherent)
}

fn build_index(first: &VbcModule) -> List<Slot> {
    let mut slots = List::new();
    'types: for (descriptor, ty) in first.types.iter().enumerate() {
        let Some(name) = first
            .get_string(ty.name)
            .filter(|name| name.len() <= MAX_NAME_BYTES)
        else {
            continue;
        };
        let Ok(descriptor) = u32::try_from(descriptor) else {
            break;
        };
        for (role, row, source) in sources(ty) {
            if slots.len() == MAX_SLOTS {
                break 'types;
            }
            let Ok(row) = u32::try_from(row) else {
                continue;
            };
            // Hash the checked envelope in wire order without building a
            // temporary copy of the donor's retained declaration.
            let Ok((bytes, digest)) = source
                .with_replay_parts(|len, parts| (len as u32, key(ty.kind, name, role, &parts)))
            else {
                continue;
            };
            slots.push(Slot {
                digest,
                descriptor,
                row,
                bytes,
                role,
            });
        }
    }
    slots.sort_unstable_by_key(|slot| slot.digest);
    slots
}

/// A byte-identical declaration only. Its binding context has not yet been
/// read. Finish that check before publishing any part of the parsed tree.
pub(crate) struct Candidate<'a> {
    origin: &'a str,
    scope: Option<&'a [u8; 32]>,
    source: &'a Source,
}

impl Candidate<'_> {
    pub(crate) fn resolve(self, origin: Option<&str>, scope: Option<&[u8; 32]>) -> Option<Source> {
        (Some(self.origin) == origin && self.scope == scope).then(|| self.source.clone())
    }
}

impl ArchiveMemberBatch<'_> {
    pub(crate) fn compatible(&self, header: &crate::format::VbcHeader) -> bool {
        use crate::format::VbcFlags;
        let profile =
            VbcFlags::NOT_INTERPRETABLE | VbcFlags::SYSTEMS_PROFILE | VbcFlags::EMBEDDED_TARGET;
        let first = &self.first.header;
        !self.slots.is_empty()
            && (header.version_major, header.version_minor)
                == (first.version_major, first.version_minor)
            && (header.flags & profile) == (first.flags & profile)
    }

    /// Read from the same archive, with the ordinary index, content, dependency
    /// and bytecode checks even if every implementation is shared.
    pub fn load_module_by_index(&self, index: usize) -> VbcResult<VbcModule> {
        let wire = self.archive.member_bytes(index)?;
        crate::deserialize::deserialize_batch_member(&wire, self)
    }

    /// Consume the index before granting mutable access to its first module.
    pub fn into_first(self) -> VbcModule {
        self.first
    }

    pub(crate) fn candidate(
        &self,
        kind: TypeKind,
        name: &str,
        role: Role,
        wire: &[u8],
    ) -> Option<Candidate<'_>> {
        if self.slots.is_empty() || name.len() > MAX_NAME_BYTES {
            return None;
        }
        let digest = key(kind, name, role, &[wire]);
        let start = self.slots.partition_point(|slot| slot.digest < digest);
        let mut found = None;
        for (probe, slot) in self.slots.as_slice()[start..]
            .iter()
            .take_while(|slot| slot.digest == digest)
            .enumerate()
        {
            if probe >= MAX_PROBES {
                return None;
            }
            if slot.role != role || slot.bytes as usize != wire.len() {
                continue;
            }
            let ty = self.first.types.get(slot.descriptor as usize)?;
            if ty.kind != kind || self.first.get_string(ty.name)? != name {
                continue;
            }
            let index = slot.row as usize;
            let (source, scope) = if role == Role::Inherent {
                (ty.source_inherent_implementations.get(index)?, None)
            } else {
                let row = if role == Role::Protocol {
                    ty.protocols.get(index)?
                } else {
                    ty.blanket_implementations.get(index)?
                };
                (
                    row.source_implementation.as_ref()?,
                    row.application.as_ref().map(|app| &app.scope),
                )
            };
            if !source.matches_replay(wire) {
                continue;
            }
            // Multiple equal candidates or excessive collision work just
            // take the existing checked decode path.
            if found.is_some() {
                return None;
            }
            let origin = bounded_origin(&self.first.name, ty.origin_module, |id| {
                self.first.get_string(id)
            })?;
            found = Some(Candidate {
                origin,
                scope,
                source,
            });
        }
        found
    }
}
