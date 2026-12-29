#![allow(missing_docs)]
//! Verified stdlib archive body-link table (T6605).
//!
//! Enables cached project/script VBC images to link against immutable standard
//! library function bodies in a `.vbca` archive BY IDENTITY rather than copying
//! and rewriting stdlib bytecode into every project image.
//!
//! Fail-closed verification guarantees:
//! - Swapped archive bytes (BLAKE3 digest mismatch) -> rejected
//! - Archive format or VBC ABI version mismatch -> rejected
//! - Missing member, renamed member, or member content-hash mismatch -> rejected
//! - Function ID, bytecode offset, bytecode length, register/param count, or
//!   bytecode slice digest mismatch -> rejected
//! - Duplicate local function ID bindings -> rejected

use super::{ARCHIVE_MAGIC, ARCHIVE_VERSION_MAJOR, VbcArchive};
use crate::format::{VERSION_MAJOR, VERSION_MINOR};
use crate::module::FunctionId;
use std::sync::Arc;
use verum_common::{List, Map, Text};

/// Magic bytes for a serialized [`ArchiveBodyLinkTable`]: `"VBLN"`.
pub const BODY_LINK_MAGIC: [u8; 4] = *b"VBLN";
/// Binary format version of [`ArchiveBodyLinkTable`].
pub const BODY_LINK_VERSION: u16 = 1;
/// Hard ceiling on link-table entries to bound untrusted deserialization.
pub const MAX_BODY_LINK_ENTRIES: usize = 262_144;
/// Hard ceiling on a single archive member name in bytes.
pub const MAX_MEMBER_NAME_BYTES: usize = 1024;

/// Errors returned when building, decoding, or verifying an [`ArchiveBodyLinkTable`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BodyLinkError {
    /// Serialized link table has invalid magic, unsupported version, or truncated payload.
    MalformedTable(Text),
    /// Target archive bytes do not match the pinned BLAKE3 digest (swapped/tampered archive).
    ArchiveDigestMismatch {
        expected: [u8; 32],
        actual: [u8; 32],
    },
    /// Archive container format version or flags changed.
    ArchiveFormatMismatch {
        expected: (u16, u16, u32),
        actual: (u16, u16, u32),
    },
    /// Target VBC ABI version disagrees with the linked table.
    VbcAbiMismatch {
        expected: (u16, u16),
        actual: (u16, u16),
    },
    /// Duplicate local function ID inside the link table.
    DuplicateLocalFunction(FunctionId),
    /// Referenced archive member is missing or moved to a different index/name.
    MemberMismatch {
        member_name: Text,
        expected_index: u32,
    },
    /// Archive member content hash differs from the link-time hash.
    MemberHashMismatch {
        member_name: Text,
        expected: u64,
        actual: u64,
    },
    /// Referenced function is absent or its signature/offset/length/digest disagrees.
    BodyIdentityMismatch {
        member_name: Text,
        archive_function: FunctionId,
        reason: Text,
    },
    /// Underlying archive member load failed validation.
    ArchiveLoadFailed {
        member_name: Text,
        reason: Text,
    },
    /// Initialization dependency graph contains a cycle.
    InitializationCycle(FunctionId),
}

impl std::fmt::Display for BodyLinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedTable(msg) => write!(f, "malformed body-link table: {msg}"),
            Self::ArchiveDigestMismatch { .. } => {
                write!(f, "archive BLAKE3 digest mismatch (swapped or modified archive)")
            }
            Self::ArchiveFormatMismatch { expected, actual } => write!(
                f,
                "archive format mismatch: expected v{}.{} flags={:#x}, got v{}.{} flags={:#x}",
                expected.0, expected.1, expected.2, actual.0, actual.1, actual.2
            ),
            Self::VbcAbiMismatch { expected, actual } => write!(
                f,
                "VBC ABI version mismatch: expected {}.{}, got {}.{}",
                expected.0, expected.1, actual.0, actual.1
            ),
            Self::DuplicateLocalFunction(fid) => {
                write!(f, "duplicate local FunctionId({}) in body-link table", fid.0)
            }
            Self::MemberMismatch {
                member_name,
                expected_index,
            } => write!(
                f,
                "archive member `{member_name}` missing or moved from index {expected_index}"
            ),
            Self::MemberHashMismatch {
                member_name,
                expected,
                actual,
            } => write!(
                f,
                "archive member `{member_name}` content hash mismatch: expected {expected:#x}, got {actual:#x}"
            ),
            Self::BodyIdentityMismatch {
                member_name,
                archive_function,
                reason,
            } => write!(
                f,
                "archive body `{member_name}`::fn({}) mismatch: {reason}",
                archive_function.0
            ),
            Self::ArchiveLoadFailed {
                member_name,
                reason,
            } => write!(f, "failed to load archive member `{member_name}`: {reason}"),
            Self::InitializationCycle(fid) => write!(
                f,
                "initialization cycle detected involving FunctionId({})",
                fid.0
            ),
        }
    }
}

impl std::error::Error for BodyLinkError {}

/// Cryptographic and ABI identity of one immutable `.vbca` archive image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchiveIdentity {
    /// BLAKE3 digest over the exact raw `.vbca` archive bytes.
    pub blake3_digest: [u8; 32],
    /// Archive container format version `(major, minor)`.
    pub archive_major: u16,
    pub archive_minor: u16,
    /// Archive header flags.
    pub archive_flags: u32,
    /// VBC bytecode ABI version `(major, minor)`.
    pub vbc_major: u16,
    pub vbc_minor: u16,
}

impl ArchiveIdentity {
    /// Derive the exact identity of a raw `.vbca` archive byte slice.
    pub fn from_archive_bytes(archive_bytes: &[u8]) -> Result<Self, BodyLinkError> {
        if archive_bytes.len() < super::ARCHIVE_HEADER_SIZE {
            return Err(BodyLinkError::MalformedTable(
                "archive shorter than 32-byte header".into(),
            ));
        }
        if archive_bytes[0..4] != ARCHIVE_MAGIC {
            return Err(BodyLinkError::MalformedTable(
                "invalid VBCA archive magic".into(),
            ));
        }
        let archive_major = u16::from_le_bytes([archive_bytes[4], archive_bytes[5]]);
        let archive_minor = u16::from_le_bytes([archive_bytes[6], archive_bytes[7]]);
        let archive_flags = u32::from_le_bytes([
            archive_bytes[8],
            archive_bytes[9],
            archive_bytes[10],
            archive_bytes[11],
        ]);
        if archive_major != ARCHIVE_VERSION_MAJOR {
            return Err(BodyLinkError::ArchiveFormatMismatch {
                expected: (ARCHIVE_VERSION_MAJOR, archive_minor, archive_flags),
                actual: (archive_major, archive_minor, archive_flags),
            });
        }
        let blake3_digest = *blake3::hash(archive_bytes).as_bytes();
        Ok(Self {
            blake3_digest,
            archive_major,
            archive_minor,
            archive_flags,
            vbc_major: VERSION_MAJOR,
            vbc_minor: VERSION_MINOR,
        })
    }
}

/// Single reference binding a project-local `FunctionId` to an immutable body
/// residing inside a verified `.vbca` archive member.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BodyLinkEntry {
    /// Function ID allocated in the referencing project/script image.
    pub local_function_id: FunctionId,
    /// Canonical archive member name (e.g. `core.text`).
    pub member_name: Text,
    /// Member ordinal inside the `.vbca` index table.
    pub member_index: u32,
    /// Member content hash recorded in the `.vbca` index entry.
    pub member_content_hash: u64,
    /// Function ID inside that archive member.
    pub archive_function_id: FunctionId,
    /// Expected bytecode start offset inside the archive member's bytecode stream.
    pub bytecode_offset: u32,
    /// Expected bytecode length in bytes.
    pub bytecode_length: u32,
    /// Expected register count of the linked body.
    pub register_count: u16,
    /// Expected parameter count of the linked body.
    pub param_count: u16,
    /// BLAKE3 digest of the exact linked bytecode slice.
    pub body_digest: [u8; 32],
}

/// Immutable, verified bytecode reference resolved from an archive member.
#[derive(Debug, Clone)]
pub struct ResolvedBody {
    pub local_function_id: FunctionId,
    pub member_name: Text,
    pub archive_function_id: FunctionId,
    pub register_count: u16,
    pub param_count: u16,
    /// Shared read-only bytecode slice owned by the loaded archive member cache.
    pub bytecode: Arc<[u8]>,
}

/// Verified mapping from project-local `FunctionId`s to immutable archive bodies.
#[derive(Debug, Clone)]
pub struct ResolvedBodyLinks {
    pub identity: ArchiveIdentity,
    bodies: Map<FunctionId, ResolvedBody>,
}

impl ResolvedBodyLinks {
    /// Look up the verified immutable body for `local_function_id`.
    #[inline]
    pub fn get(&self, local_function_id: FunctionId) -> Option<&ResolvedBody> {
        self.bodies.get(&local_function_id)
    }

    /// Number of verified linked bodies.
    #[inline]
    pub fn len(&self) -> usize {
        self.bodies.len()
    }

    /// True if no archive bodies are linked.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bodies.is_empty()
    }
}

/// Table of identity-checked archive body links carried by a cached project image.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchiveBodyLinkTable {
    pub identity: ArchiveIdentity,
    pub entries: List<BodyLinkEntry>,
}

impl ArchiveBodyLinkTable {
    /// Build a verified body-link table for `(local_fid, member_name, archive_fid)` triples
    /// against an immutable `.vbca` archive byte image and its opened [`VbcArchive`].
    pub fn build(
        archive_bytes: &[u8],
        archive: &VbcArchive,
        requests: &[(FunctionId, &str, FunctionId)],
    ) -> Result<Self, BodyLinkError> {
        let identity = ArchiveIdentity::from_archive_bytes(archive_bytes)?;
        let mut seen_local = verum_common::Set::new();
        let mut member_cache: Map<Text, (u32, u64, crate::VbcModule)> = Map::new();
        let mut entries = List::new();

        for &(local_fid, member_name, archive_fid) in requests {
            if !seen_local.insert(local_fid) {
                return Err(BodyLinkError::DuplicateLocalFunction(local_fid));
            }
            if member_name.len() > MAX_MEMBER_NAME_BYTES {
                return Err(BodyLinkError::MalformedTable(
                    "member name exceeds MAX_MEMBER_NAME_BYTES".into(),
                ));
            }
            let key = Text::from(member_name);
            if !member_cache.contains_key(&key) {
                let (idx, entry) = archive
                    .index
                    .iter()
                    .enumerate()
                    .find(|(_, e)| e.name == member_name)
                    .ok_or_else(|| BodyLinkError::MemberMismatch {
                        member_name: key.clone(),
                        expected_index: 0,
                    })?;
                let module = archive.load_module_by_index(idx).map_err(|e| {
                    BodyLinkError::ArchiveLoadFailed {
                        member_name: key.clone(),
                        reason: e.to_string().into(),
                    }
                })?;
                member_cache.insert(key.clone(), (idx as u32, entry.content_hash, module));
            }
            let (member_index, member_content_hash, module) =
                member_cache.get(&key).expect("populated above");
            let desc = module.get_function(archive_fid).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: key.clone(),
                    archive_function: archive_fid,
                    reason: "function id not found in archive member".into(),
                }
            })?;
            let start = desc.bytecode_offset as usize;
            let end = start.checked_add(desc.bytecode_length as usize).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: key.clone(),
                    archive_function: archive_fid,
                    reason: "bytecode range overflow".into(),
                }
            })?;
            let slice = module.bytecode.get(start..end).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: key.clone(),
                    archive_function: archive_fid,
                    reason: "bytecode range exceeds member bytecode stream".into(),
                }
            })?;
            let param_count = u16::try_from(desc.params.len()).map_err(|_| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: key.clone(),
                    archive_function: archive_fid,
                    reason: "parameter count exceeds u16".into(),
                }
            })?;
            let body_digest = *blake3::hash(slice).as_bytes();
            entries.push(BodyLinkEntry {
                local_function_id: local_fid,
                member_name: key,
                member_index: *member_index,
                member_content_hash: *member_content_hash,
                archive_function_id: archive_fid,
                bytecode_offset: desc.bytecode_offset,
                bytecode_length: desc.bytecode_length,
                register_count: desc.register_count,
                param_count,
                body_digest,
            });
        }

        Ok(Self { identity, entries })
    }

    /// Verify every identity, version, member hash, offset, length, signature,
    /// and bytecode digest against `archive_bytes` / `archive` and return
    /// immutable shared bytecode references. Fails closed on ANY discrepancy.
    pub fn verify_and_resolve(
        &self,
        archive_bytes: &[u8],
        archive: &VbcArchive,
    ) -> Result<ResolvedBodyLinks, BodyLinkError> {
        let actual = ArchiveIdentity::from_archive_bytes(archive_bytes)?;
        if actual.blake3_digest != self.identity.blake3_digest {
            return Err(BodyLinkError::ArchiveDigestMismatch {
                expected: self.identity.blake3_digest,
                actual: actual.blake3_digest,
            });
        }
        if (actual.archive_major, actual.archive_minor, actual.archive_flags)
            != (
                self.identity.archive_major,
                self.identity.archive_minor,
                self.identity.archive_flags,
            )
        {
            return Err(BodyLinkError::ArchiveFormatMismatch {
                expected: (
                    self.identity.archive_major,
                    self.identity.archive_minor,
                    self.identity.archive_flags,
                ),
                actual: (
                    actual.archive_major,
                    actual.archive_minor,
                    actual.archive_flags,
                ),
            });
        }
        if (actual.vbc_major, actual.vbc_minor)
            != (self.identity.vbc_major, self.identity.vbc_minor)
        {
            return Err(BodyLinkError::VbcAbiMismatch {
                expected: (self.identity.vbc_major, self.identity.vbc_minor),
                actual: (actual.vbc_major, actual.vbc_minor),
            });
        }

        let mut loaded_members: Map<u32, crate::VbcModule> = Map::new();
        let mut bodies: Map<FunctionId, ResolvedBody> = Map::new();

        for entry in &self.entries {
            if bodies.contains_key(&entry.local_function_id) {
                return Err(BodyLinkError::DuplicateLocalFunction(entry.local_function_id));
            }
            let idx = entry.member_index as usize;
            let idx_entry = archive.index.get(idx).ok_or_else(|| {
                BodyLinkError::MemberMismatch {
                    member_name: entry.member_name.clone(),
                    expected_index: entry.member_index,
                }
            })?;
            if idx_entry.name != entry.member_name.as_str() {
                return Err(BodyLinkError::MemberMismatch {
                    member_name: entry.member_name.clone(),
                    expected_index: entry.member_index,
                });
            }
            if idx_entry.content_hash != entry.member_content_hash {
                return Err(BodyLinkError::MemberHashMismatch {
                    member_name: entry.member_name.clone(),
                    expected: entry.member_content_hash,
                    actual: idx_entry.content_hash,
                });
            }
            if !loaded_members.contains_key(&entry.member_index) {
                let module = archive.load_module_by_index(idx).map_err(|e| {
                    BodyLinkError::ArchiveLoadFailed {
                        member_name: entry.member_name.clone(),
                        reason: e.to_string().into(),
                    }
                })?;
                loaded_members.insert(entry.member_index, module);
            }
            let module = loaded_members.get(&entry.member_index).expect("loaded above");
            let desc = module.get_function(entry.archive_function_id).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: "function missing in archive member".into(),
                }
            })?;
            if desc.bytecode_offset != entry.bytecode_offset
                || desc.bytecode_length != entry.bytecode_length
            {
                return Err(BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: format!(
                        "bytecode span mismatch: expected {}..+{}, got {}..+{}",
                        entry.bytecode_offset,
                        entry.bytecode_length,
                        desc.bytecode_offset,
                        desc.bytecode_length
                    )
                    .into(),
                });
            }
            if desc.register_count != entry.register_count
                || desc.params.len() != usize::from(entry.param_count)
            {
                return Err(BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: format!(
                        "frame signature mismatch: expected regs={} params={}, got regs={} params={}",
                        entry.register_count,
                        entry.param_count,
                        desc.register_count,
                        desc.params.len()
                    )
                    .into(),
                });
            }
            let start = desc.bytecode_offset as usize;
            let end = start.checked_add(desc.bytecode_length as usize).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: "bytecode span overflow".into(),
                }
            })?;
            let slice = module.bytecode.get(start..end).ok_or_else(|| {
                BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: "bytecode span out of bounds".into(),
                }
            })?;
            let actual_digest = *blake3::hash(slice).as_bytes();
            if actual_digest != entry.body_digest {
                return Err(BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: "bytecode slice BLAKE3 digest mismatch".into(),
                });
            }
            bodies.insert(
                entry.local_function_id,
                ResolvedBody {
                    local_function_id: entry.local_function_id,
                    member_name: entry.member_name.clone(),
                    archive_function_id: entry.archive_function_id,
                    register_count: desc.register_count,
                    param_count: entry.param_count,
                    bytecode: Arc::from(slice),
                },
            );
        }

        Ok(ResolvedBodyLinks {
            identity: actual,
            bodies,
        })
    }

    /// Deterministic binary encoding (`"VBLN"` header + identity + entries).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&BODY_LINK_MAGIC);
        out.extend_from_slice(&BODY_LINK_VERSION.to_le_bytes());
        out.extend_from_slice(&self.identity.blake3_digest);
        out.extend_from_slice(&self.identity.archive_major.to_le_bytes());
        out.extend_from_slice(&self.identity.archive_minor.to_le_bytes());
        out.extend_from_slice(&self.identity.archive_flags.to_le_bytes());
        out.extend_from_slice(&self.identity.vbc_major.to_le_bytes());
        out.extend_from_slice(&self.identity.vbc_minor.to_le_bytes());
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for e in &self.entries {
            out.extend_from_slice(&e.local_function_id.0.to_le_bytes());
            let name_bytes = e.member_name.as_bytes();
            out.extend_from_slice(&(name_bytes.len() as u16).to_le_bytes());
            out.extend_from_slice(name_bytes);
            out.extend_from_slice(&e.member_index.to_le_bytes());
            out.extend_from_slice(&e.member_content_hash.to_le_bytes());
            out.extend_from_slice(&e.archive_function_id.0.to_le_bytes());
            out.extend_from_slice(&e.bytecode_offset.to_le_bytes());
            out.extend_from_slice(&e.bytecode_length.to_le_bytes());
            out.extend_from_slice(&e.register_count.to_le_bytes());
            out.extend_from_slice(&e.param_count.to_le_bytes());
            out.extend_from_slice(&e.body_digest);
        }
        out
    }

    /// Bounded fail-closed binary decoding of [`ArchiveBodyLinkTable`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BodyLinkError> {
        let mut cursor = 0usize;
        let take = |cursor: &mut usize, n: usize| -> Result<&[u8], BodyLinkError> {
            let end = cursor
                .checked_add(n)
                .ok_or_else(|| BodyLinkError::MalformedTable("offset overflow".into()))?;
            let slice = bytes
                .get(*cursor..end)
                .ok_or_else(|| BodyLinkError::MalformedTable("unexpected EOF".into()))?;
            *cursor = end;
            Ok(slice)
        };
        if take(&mut cursor, 4)? != BODY_LINK_MAGIC {
            return Err(BodyLinkError::MalformedTable("invalid VBLN magic".into()));
        }
        let ver = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        if ver != BODY_LINK_VERSION {
            return Err(BodyLinkError::MalformedTable(
                format!("unsupported VBLN version {ver}").into(),
            ));
        }
        let mut blake3_digest = [0u8; 32];
        blake3_digest.copy_from_slice(take(&mut cursor, 32)?);
        let archive_major = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        let archive_minor = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        let archive_flags = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
        let vbc_major = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        let vbc_minor = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
        let count = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()) as usize;
        if count > MAX_BODY_LINK_ENTRIES {
            return Err(BodyLinkError::MalformedTable(
                format!("entry count {count} exceeds limit").into(),
            ));
        }

        let mut entries = List::new();
        for _ in 0..count {
            let local_function_id =
                FunctionId(u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()));
            let name_len = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap()) as usize;
            if name_len > MAX_MEMBER_NAME_BYTES {
                return Err(BodyLinkError::MalformedTable(
                    "member name exceeds limit".into(),
                ));
            }
            let name_raw = take(&mut cursor, name_len)?;
            let member_name = Text::from(
                std::str::from_utf8(name_raw)
                    .map_err(|_| BodyLinkError::MalformedTable("invalid UTF-8 member name".into()))?,
            );
            let member_index = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let member_content_hash =
                u64::from_le_bytes(take(&mut cursor, 8)?.try_into().unwrap());
            let archive_function_id =
                FunctionId(u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()));
            let bytecode_offset = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let bytecode_length = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let register_count = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
            let param_count = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
            let mut body_digest = [0u8; 32];
            body_digest.copy_from_slice(take(&mut cursor, 32)?);
            entries.push(BodyLinkEntry {
                local_function_id,
                member_name,
                member_index,
                member_content_hash,
                archive_function_id,
                bytecode_offset,
                bytecode_length,
                register_count,
                param_count,
                body_digest,
            });
        }
        if cursor != bytes.len() {
            return Err(BodyLinkError::MalformedTable(
                "trailing bytes after body-link table".into(),
            ));
        }

        Ok(Self {
            identity: ArchiveIdentity {
                blake3_digest,
                archive_major,
                archive_minor,
                archive_flags,
                vbc_major,
                vbc_minor,
            },
            entries,
        })
    }

    /// Compact a compiled project [`crate::VbcModule`] against an immutable
    /// `.vbca` archive: every function whose final bytecode slice and ABI
    /// (`register_count`, `param_count`) match an archive member body by
    /// 256-bit BLAKE3 identity is stripped from `module.bytecode` (replaced by
    /// a zero-byte stub) and recorded in the returned [`ArchiveBodyLinkTable`].
    ///
    /// Local and relocated functions remain tightly packed in `module.bytecode`
    /// with updated `bytecode_offset`s. Returns exact before/after ownership
    /// counts and byte totals in [`BodyLinkCompactionReport`].
    pub fn compact_module(
        module: &mut crate::VbcModule,
        archive_bytes: &[u8],
        archive: &VbcArchive,
    ) -> Result<(Self, BodyLinkCompactionReport), BodyLinkError> {
        let identity = ArchiveIdentity::from_archive_bytes(archive_bytes)?;

        // Index all non-empty immutable archive bodies by
        // (body_blake3, register_count, param_count) -> canonical entry template.
        #[derive(Clone)]
        struct Candidate {
            member_name: Text,
            member_index: u32,
            member_content_hash: u64,
            archive_function_id: FunctionId,
            bytecode_offset: u32,
            bytecode_length: u32,
        }
        let mut catalog: Map<([u8; 32], u16, u16), Candidate> = Map::new();
        for (member_idx, entry) in archive.index.iter().enumerate() {
            if entry.name.len() > MAX_MEMBER_NAME_BYTES {
                continue;
            }
            let member = archive.load_module_by_index(member_idx).map_err(|e| {
                BodyLinkError::ArchiveLoadFailed {
                    member_name: Text::from(entry.name.as_str()),
                    reason: Text::from(e.to_string()),
                }
            })?;
            for f in &member.functions {
                if f.bytecode_length == 0 {
                    continue;
                }
                let start = f.bytecode_offset as usize;
                let Some(end) = start.checked_add(f.bytecode_length as usize) else {
                    continue;
                };
                let Some(slice) = member.bytecode.get(start..end) else {
                    continue;
                };
                let digest = *blake3::hash(slice).as_bytes();
                let key = (digest, f.register_count, f.params.len() as u16);
                catalog.entry(key).or_insert_with(|| Candidate {
                    member_name: Text::from(entry.name.as_str()),
                    member_index: member_idx as u32,
                    member_content_hash: entry.content_hash,
                    archive_function_id: f.id,
                    bytecode_offset: f.bytecode_offset,
                    bytecode_length: f.bytecode_length,
                });
            }
        }

        let before_bytes = module.bytecode.len();
        let old_bytecode = std::mem::take(&mut module.bytecode);
        let mut new_bytecode = Vec::new();
        let mut entries = List::new();
        let mut linked_functions = 0usize;
        let mut linked_bytes = 0usize;
        let mut local_functions = 0usize;
        let mut local_bytes = 0usize;

        for f in &mut module.functions {
            if f.bytecode_length == 0 {
                local_functions += 1;
                continue;
            }
            let start = f.bytecode_offset as usize;
            let Some(end) = start.checked_add(f.bytecode_length as usize) else {
                return Err(BodyLinkError::MalformedTable(
                    format!("project fn({}) bytecode range overflows", f.id.0).into(),
                ));
            };
            let Some(slice) = old_bytecode.get(start..end) else {
                return Err(BodyLinkError::MalformedTable(
                    format!("project fn({}) bytecode range out of bounds", f.id.0).into(),
                ));
            };
            let digest = *blake3::hash(slice).as_bytes();
            let key = (digest, f.register_count, f.params.len() as u16);
            if let Some(cand) = catalog.get(&key) {
                entries.push(BodyLinkEntry {
                    local_function_id: f.id,
                    member_name: cand.member_name.clone(),
                    member_index: cand.member_index,
                    member_content_hash: cand.member_content_hash,
                    archive_function_id: cand.archive_function_id,
                    bytecode_offset: cand.bytecode_offset,
                    bytecode_length: cand.bytecode_length,
                    register_count: f.register_count,
                    param_count: f.params.len() as u16,
                    body_digest: digest,
                });
                f.bytecode_offset = 0;
                f.bytecode_length = 0;
                linked_functions += 1;
                linked_bytes += slice.len();
            } else {
                let new_off = new_bytecode.len() as u32;
                new_bytecode.extend_from_slice(slice);
                f.bytecode_offset = new_off;
                local_functions += 1;
                local_bytes += slice.len();
            }
        }

        let after_bytes = new_bytecode.len();
        module.bytecode = new_bytecode;

        let report = BodyLinkCompactionReport {
            before_bytes,
            after_bytes,
            linked_bytes,
            local_bytes,
            linked_functions,
            local_functions,
        };
        Ok((Self { identity, entries }, report))
    }
}

/// Exact before/after byte & function ownership accounting for [`ArchiveBodyLinkTable::compact_module`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BodyLinkCompactionReport {
    pub before_bytes: usize,
    pub after_bytes: usize,
    pub linked_bytes: usize,
    pub local_bytes: usize,
    pub linked_functions: usize,
    pub local_functions: usize,
}

/// Iterative 3-color cycle detector for static/module initialization edges (T6605).
///
/// Uses an explicit stack (zero native recursion) and rejects any initialization
/// cycle fail-closed with [`BodyLinkError::InitializationCycle`].
pub fn validate_initialization_acyclic(
    edges: &[(FunctionId, List<FunctionId>)],
) -> Result<(), BodyLinkError> {
    let mut adj: Map<FunctionId, &[FunctionId]> = Map::new();
    for (node, deps) in edges {
        adj.insert(*node, deps.as_slice());
    }
    // 0 = unvisited, 1 = visiting (on active path), 2 = done
    let mut color: Map<FunctionId, u8> = Map::new();
    let mut stack: Vec<(FunctionId, usize)> = Vec::new();

    for &(start, _) in edges {
        if color.get(&start).copied().unwrap_or(0) != 0 {
            continue;
        }
        color.insert(start, 1);
        stack.push((start, 0));
        while let Some((node, next_idx)) = stack.pop() {
            let deps = adj.get(&node).copied().unwrap_or(&[]);
            if next_idx < deps.len() {
                stack.push((node, next_idx + 1));
                let dep = deps[next_idx];
                match color.get(&dep).copied().unwrap_or(0) {
                    1 => return Err(BodyLinkError::InitializationCycle(dep)),
                    0 => {
                        color.insert(dep, 1);
                        stack.push((dep, 0));
                    }
                    _ => {}
                }
            } else {
                color.insert(node, 2);
            }
        }
    }
    Ok(())
}
