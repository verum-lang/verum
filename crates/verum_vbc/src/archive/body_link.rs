#![allow(missing_docs)]
//! Verified stdlib archive body-link table (T6605, VBLN v1 & v2).
//!
//! Enables cached project/script VBC images to link against immutable standard
//! library function bodies in a `.vbca` archive BY IDENTITY rather than copying
//! stdlib bytecode into every project image. Supports both:
//! - Direct zero-copy links (`relocation_plan_index: None`) for byte-identical bodies
//! - Relocated links (`relocation_plan_index: Some(i)`) carrying a compact,
//!   checked per-member pool translation plan (`FunctionId`, `StringId`,
//!   `ConstId`, `ProtocolId`, `TypeId`) verified by BLAKE3 both before and after
//!   relocation.
//!
//! Fail-closed verification guarantees:
//! - Swapped archive bytes (BLAKE3 digest mismatch) -> rejected
//! - Archive format or VBC ABI version mismatch -> rejected
//! - Missing member, renamed member, or member content-hash mismatch -> rejected
//! - Function ID, bytecode offset, bytecode length, register/param count,
//!   pre-relocation archive digest, or post-relocation digest mismatch -> rejected
//! - Duplicate local function IDs, duplicate/conflicting relocation keys,
//!   invalid pool tags, or out-of-range plan indices -> rejected

use super::{ARCHIVE_MAGIC, ARCHIVE_VERSION_MAJOR, VbcArchive};
use crate::bytecode::{decode_relocatable, encode_instructions_with_fixup};
use crate::bytecode_remap::{IdRemap, rewrite_instruction_ids, rewrite_named_operands};
use crate::format::{VERSION_MAJOR, VERSION_MINOR};
use crate::module::{ConstId, FunctionDescriptor, FunctionId, VbcModule, declaration_origin};
use crate::types::{ProtocolId, StringId, TypeId};
use std::cell::RefCell;
use std::sync::Arc;
use verum_common::{List, Map, Maybe, Set, Text};

/// Magic bytes for a serialized [`ArchiveBodyLinkTable`]: `"VBLN"`.
pub const BODY_LINK_MAGIC: [u8; 4] = *b"VBLN";
/// V1 wire format (direct zero-copy links only).
pub const BODY_LINK_VERSION_V1: u16 = 1;
/// Current V2 wire format (direct + checked per-member relocated links).
pub const BODY_LINK_VERSION: u16 = 2;
/// Hard ceiling on link-table entries to bound untrusted deserialization.
pub const MAX_BODY_LINK_ENTRIES: usize = 262_144;
/// Hard ceiling on a single archive member name in bytes.
pub const MAX_MEMBER_NAME_BYTES: usize = 1024;
/// Hard ceiling on per-member relocation plans in one link table.
pub const MAX_RELOC_PLANS: usize = 4_096;
/// Hard ceiling on ID bindings in a single relocation plan.
pub const MAX_RELOC_BINDINGS_PER_PLAN: usize = 262_144;

/// Distinct VBC operand ID pools translated by a [`MemberRelocationPlan`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum RelocationPool {
    Function = 0,
    String = 1,
    Const = 2,
    Protocol = 3,
    Type = 4,
}

impl RelocationPool {
    pub fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Function),
            1 => Some(Self::String),
            2 => Some(Self::Const),
            3 => Some(Self::Protocol),
            4 => Some(Self::Type),
            _ => None,
        }
    }
}

/// Checked per-archive-member ID translation table (`(pool, archive_id) -> local_id`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemberRelocationPlan {
    /// Archive member index this plan applies to.
    pub member_index: u32,
    /// Member content hash recorded in the `.vbca` index entry.
    pub member_content_hash: u64,
    /// Strictly deduplicated `(pool, archive_id, local_id)` bindings.
    pub bindings: List<(RelocationPool, u32, u32)>,
}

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
    /// Checked bytecode relocation failed on malformed instructions or invalid targets.
    RelocationFailed {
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
            Self::RelocationFailed {
                member_name,
                archive_function,
                reason,
            } => write!(
                f,
                "archive body `{member_name}`::fn({}) relocation failed: {reason}",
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
    /// Optional index into [`ArchiveBodyLinkTable::relocation_plans`].
    /// `None` binds the exact raw archive bytecode slice with zero relocation.
    pub relocation_plan_index: Option<u32>,
    /// BLAKE3 digest of the raw immutable archive bytecode slice (pre-relocation).
    pub archive_body_digest: [u8; 32],
    /// BLAKE3 digest of the final executable bytecode slice (post-relocation;
    /// equals `archive_body_digest` when `relocation_plan_index` is `None`).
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
    pub relocation_plans: List<MemberRelocationPlan>,
    pub entries: List<BodyLinkEntry>,
}

#[derive(Default)]
struct OperandRecorder(RefCell<List<(RelocationPool, u32)>>);

#[derive(Default, Clone)]
struct PoolNamespace(Map<(RelocationPool, u32), u32>);

impl IdRemap for OperandRecorder {
    fn map_function(&self, src: FunctionId) -> FunctionId {
        self.0.borrow_mut().push((RelocationPool::Function, src.0));
        src
    }
    fn map_string(&self, src: StringId) -> StringId {
        self.0.borrow_mut().push((RelocationPool::String, src.0));
        src
    }
    fn map_const(&self, src: ConstId) -> ConstId {
        self.0.borrow_mut().push((RelocationPool::Const, src.0));
        src
    }
    fn map_protocol(&self, src: ProtocolId) -> ProtocolId {
        self.0.borrow_mut().push((RelocationPool::Protocol, src.0));
        src
    }
    fn map_type_id(&self, src: TypeId) -> TypeId {
        self.0.borrow_mut().push((RelocationPool::Type, src.0));
        src
    }
}

impl IdRemap for PoolNamespace {
    fn map_function(&self, src: FunctionId) -> FunctionId {
        FunctionId(
            self.0
                .get(&(RelocationPool::Function, src.0))
                .copied()
                .unwrap_or(src.0),
        )
    }
    fn map_string(&self, src: StringId) -> StringId {
        StringId(
            self.0
                .get(&(RelocationPool::String, src.0))
                .copied()
                .unwrap_or(src.0),
        )
    }
    fn map_const(&self, src: ConstId) -> ConstId {
        ConstId(
            self.0
                .get(&(RelocationPool::Const, src.0))
                .copied()
                .unwrap_or(src.0),
        )
    }
    fn map_protocol(&self, src: ProtocolId) -> ProtocolId {
        ProtocolId(
            self.0
                .get(&(RelocationPool::Protocol, src.0))
                .copied()
                .unwrap_or(src.0),
        )
    }
    fn map_type_id(&self, src: TypeId) -> TypeId {
        TypeId(
            self.0
                .get(&(RelocationPool::Type, src.0))
                .copied()
                .unwrap_or(src.0),
        )
    }
}

fn visit_instruction_ids(op: &mut crate::Instruction, remap: &dyn IdRemap) -> bool {
    if rewrite_named_operands(op, |s| Some(remap.map_string(StringId(s)).0)).is_err() {
        return false;
    }
    rewrite_instruction_ids(op, remap);
    true
}

impl PoolNamespace {
    /// Infer and verify consistent pool bindings transforming `source` (archive body)
    /// into `linked` (project body). Commits new constraints to `self` ONLY when
    /// every operand matches and bit-exact re-encoding reproduces `linked`.
    fn infer_and_verify(&mut self, source: &[u8], linked: &[u8]) -> bool {
        let Ok(mut ops) = decode_relocatable(source) else {
            return false;
        };
        let Ok(mut target) = decode_relocatable(linked) else {
            return false;
        };
        if ops.len() != target.len() {
            return false;
        }
        let from = OperandRecorder::default();
        let to = OperandRecorder::default();
        for (a, b) in ops.iter_mut().zip(&mut target) {
            if std::mem::discriminant(a) != std::mem::discriminant(b) {
                return false;
            }
            if !visit_instruction_ids(a, &from) || !visit_instruction_ids(b, &to) {
                return false;
            }
        }
        let from = from.0.into_inner();
        let to = to.0.into_inner();
        if from.len() != to.len() {
            return false;
        }
        let mut local = PoolNamespace::default();
        for (key, (kind, value)) in from.into_iter().zip(to) {
            if key.0 != kind
                || self.0.get(&key).is_some_and(|&old| old != value)
                || local.0.insert(key, value).is_some_and(|old| old != value)
            {
                return false;
            }
        }
        for op in &mut ops {
            if !visit_instruction_ids(op, &local) {
                return false;
            }
        }
        let mut output = Vec::new();
        encode_instructions_with_fixup(&ops, &mut output);
        if output.as_slice() != linked {
            return false;
        }
        self.0.extend(local.0);
        true
    }

    fn apply_checked(
        &self,
        source: &[u8],
        member_name: &Text,
        archive_function: FunctionId,
    ) -> Result<Vec<u8>, BodyLinkError> {
        let mut ops = decode_relocatable(source).map_err(|e| BodyLinkError::RelocationFailed {
            member_name: member_name.clone(),
            archive_function,
            reason: format!("decode_relocatable failed: {e}").into(),
        })?;
        for op in &mut ops {
            if !visit_instruction_ids(op, self) {
                return Err(BodyLinkError::RelocationFailed {
                    member_name: member_name.clone(),
                    archive_function,
                    reason: "malformed named operand during relocation".into(),
                });
            }
        }
        let mut out = Vec::new();
        encode_instructions_with_fixup(&ops, &mut out);
        Ok(out)
    }

    fn to_sorted_changed_bindings(&self) -> List<(RelocationPool, u32, u32)> {
        let mut items: Vec<(RelocationPool, u32, u32)> = self
            .0
            .iter()
            .filter_map(|(&(pool, src), &dst)| (src != dst).then_some((pool, src, dst)))
            .collect();
        items.sort_unstable();
        List::from(items)
    }
}

#[derive(PartialEq, Eq, Hash)]
struct StructuralCandidateKey {
    source_digest: Option<(u16, [u8; 32], Maybe<[u8; 32]>, Text)>,
    name: Text,
    register_count: u16,
    param_count: u16,
    type_param_count: u16,
    owned_value_parameters: bool,
    closure_capture_count: Maybe<u16>,
    calling_convention: crate::module::CallingConvention,
}

fn structural_candidate_key(m: &VbcModule, f: &FunctionDescriptor) -> Option<StructuralCandidateKey> {
    let name = Text::from(m.get_string(f.name)?);
    let param_count = u16::try_from(f.params.len()).ok()?;
    let type_param_count = u16::try_from(f.type_params.len()).ok()?;
    let source_digest = if let Some(source) = f.source_definition {
        let owner = declaration_origin(&m.name, f.origin_module, |s| m.get_string(s)).ok()?;
        Some((source.version, source.digest, source.implementation_scope, Text::from(owner)))
    } else {
        None
    };
    Some(StructuralCandidateKey {
        source_digest,
        name,
        register_count: f.register_count,
        param_count,
        type_param_count,
        owned_value_parameters: f.owned_value_parameters,
        closure_capture_count: f.closure_capture_count,
        calling_convention: f.calling_convention,
    })
}

impl ArchiveBodyLinkTable {
    /// Build a verified direct body-link table for `(local_fid, member_name, archive_fid)`
    /// triples against an immutable `.vbca` archive byte image and its opened [`VbcArchive`].
    pub fn build(
        archive_bytes: &[u8],
        archive: &VbcArchive,
        requests: &[(FunctionId, &str, FunctionId)],
    ) -> Result<Self, BodyLinkError> {
        let identity = ArchiveIdentity::from_archive_bytes(archive_bytes)?;
        let mut seen_local = Set::new();
        let mut member_cache: Map<Text, (u32, u64, VbcModule)> = Map::new();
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
                relocation_plan_index: None,
                archive_body_digest: body_digest,
                body_digest,
            });
        }

        Ok(Self {
            identity,
            relocation_plans: List::new(),
            entries,
        })
    }

    /// Verify every identity, version, member hash, relocation plan, offset,
    /// length, signature, pre-relocation digest, and post-relocation digest
    /// against `archive_bytes` / `archive`, returning immutable shared bytecode
    /// references. Fails closed on ANY discrepancy.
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
        if self.relocation_plans.len() > MAX_RELOC_PLANS {
            return Err(BodyLinkError::MalformedTable(
                "relocation plan count exceeds limit".into(),
            ));
        }

        // Validate every MemberRelocationPlan upfront before relocating any body.
        let mut plan_lookups: List<(u32, PoolNamespace)> =
            List::with_capacity(self.relocation_plans.len());
        for plan in &self.relocation_plans {
            if plan.bindings.len() > MAX_RELOC_BINDINGS_PER_PLAN {
                return Err(BodyLinkError::MalformedTable(
                    "relocation plan binding count exceeds limit".into(),
                ));
            }
            let idx = plan.member_index as usize;
            let idx_entry = archive.index.get(idx).ok_or_else(|| {
                BodyLinkError::MemberMismatch {
                    member_name: format!("member#{idx}").into(),
                    expected_index: plan.member_index,
                }
            })?;
            if idx_entry.content_hash != plan.member_content_hash {
                return Err(BodyLinkError::MemberHashMismatch {
                    member_name: Text::from(idx_entry.name.as_str()),
                    expected: plan.member_content_hash,
                    actual: idx_entry.content_hash,
                });
            }
            let mut ns = PoolNamespace::default();
            for &(pool, src, dst) in &plan.bindings {
                if ns.0.insert((pool, src), dst).is_some() {
                    return Err(BodyLinkError::MalformedTable(
                        format!(
                            "duplicate relocation binding for pool {:?} id {src} in member {}",
                            pool, plan.member_index
                        )
                        .into(),
                    ));
                }
            }
            plan_lookups.push((plan.member_index, ns));
        }

        let mut loaded_members: Map<u32, VbcModule> = Map::new();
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
            let raw_digest = *blake3::hash(slice).as_bytes();
            if raw_digest != entry.archive_body_digest {
                return Err(BodyLinkError::BodyIdentityMismatch {
                    member_name: entry.member_name.clone(),
                    archive_function: entry.archive_function_id,
                    reason: "raw archive bytecode slice BLAKE3 digest mismatch".into(),
                });
            }

            let resolved_bytes: Arc<[u8]> = match entry.relocation_plan_index {
                None => {
                    if raw_digest != entry.body_digest {
                        return Err(BodyLinkError::BodyIdentityMismatch {
                            member_name: entry.member_name.clone(),
                            archive_function: entry.archive_function_id,
                            reason: "bytecode slice BLAKE3 digest mismatch".into(),
                        });
                    }
                    Arc::from(slice)
                }
                Some(plan_idx) => {
                    let (plan_member, ns) = plan_lookups.get(plan_idx as usize).ok_or_else(|| {
                        BodyLinkError::MalformedTable(
                            format!("relocation plan index {plan_idx} out of range").into(),
                        )
                    })?;
                    if *plan_member != entry.member_index {
                        return Err(BodyLinkError::MemberMismatch {
                            member_name: entry.member_name.clone(),
                            expected_index: *plan_member,
                        });
                    }
                    let relocated =
                        ns.apply_checked(slice, &entry.member_name, entry.archive_function_id)?;
                    let post_digest = *blake3::hash(&relocated).as_bytes();
                    if post_digest != entry.body_digest {
                        return Err(BodyLinkError::BodyIdentityMismatch {
                            member_name: entry.member_name.clone(),
                            archive_function: entry.archive_function_id,
                            reason: "post-relocation bytecode BLAKE3 digest mismatch".into(),
                        });
                    }
                    Arc::from(relocated)
                }
            };

            bodies.insert(
                entry.local_function_id,
                ResolvedBody {
                    local_function_id: entry.local_function_id,
                    member_name: entry.member_name.clone(),
                    archive_function_id: entry.archive_function_id,
                    register_count: desc.register_count,
                    param_count: entry.param_count,
                    bytecode: resolved_bytes,
                },
            );
        }

        Ok(ResolvedBodyLinks {
            identity: actual,
            bodies,
        })
    }

    /// Deterministic binary encoding (`"VBLN"` v2 header + identity + relocation plans + entries).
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
        out.extend_from_slice(&(self.relocation_plans.len() as u32).to_le_bytes());
        for plan in &self.relocation_plans {
            out.extend_from_slice(&plan.member_index.to_le_bytes());
            out.extend_from_slice(&plan.member_content_hash.to_le_bytes());
            out.extend_from_slice(&(plan.bindings.len() as u32).to_le_bytes());
            for &(pool, src, dst) in &plan.bindings {
                out.push(pool as u8);
                out.extend_from_slice(&src.to_le_bytes());
                out.extend_from_slice(&dst.to_le_bytes());
            }
        }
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
            out.extend_from_slice(&e.relocation_plan_index.unwrap_or(u32::MAX).to_le_bytes());
            out.extend_from_slice(&e.archive_body_digest);
            out.extend_from_slice(&e.body_digest);
        }
        out
    }

    /// Bounded fail-closed binary decoding of [`ArchiveBodyLinkTable`] (supports VBLN v1 and v2).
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
        if ver != BODY_LINK_VERSION_V1 && ver != BODY_LINK_VERSION {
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

        let mut relocation_plans = List::new();
        if ver == BODY_LINK_VERSION {
            let plan_count =
                u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()) as usize;
            if plan_count > MAX_RELOC_PLANS {
                return Err(BodyLinkError::MalformedTable(
                    format!("relocation plan count {plan_count} exceeds limit").into(),
                ));
            }
            for _ in 0..plan_count {
                let member_index = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
                let member_content_hash =
                    u64::from_le_bytes(take(&mut cursor, 8)?.try_into().unwrap());
                let binding_count =
                    u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()) as usize;
                if binding_count > MAX_RELOC_BINDINGS_PER_PLAN {
                    return Err(BodyLinkError::MalformedTable(
                        format!("binding count {binding_count} exceeds limit").into(),
                    ));
                }
                let mut bindings = List::with_capacity(binding_count);
                for _ in 0..binding_count {
                    let tag = take(&mut cursor, 1)?[0];
                    let pool = RelocationPool::from_byte(tag).ok_or_else(|| {
                        BodyLinkError::MalformedTable(
                            format!("invalid relocation pool tag {tag}").into(),
                        )
                    })?;
                    let src = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
                    let dst = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
                    bindings.push((pool, src, dst));
                }
                relocation_plans.push(MemberRelocationPlan {
                    member_index,
                    member_content_hash,
                    bindings,
                });
            }
        }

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
            let member_name = Text::from(std::str::from_utf8(name_raw).map_err(|_| {
                BodyLinkError::MalformedTable("invalid UTF-8 member name".into())
            })?);
            let member_index = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let member_content_hash =
                u64::from_le_bytes(take(&mut cursor, 8)?.try_into().unwrap());
            let archive_function_id =
                FunctionId(u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap()));
            let bytecode_offset = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let bytecode_length = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
            let register_count = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
            let param_count = u16::from_le_bytes(take(&mut cursor, 2)?.try_into().unwrap());
            let (relocation_plan_index, archive_body_digest, body_digest) =
                if ver == BODY_LINK_VERSION {
                    let raw_plan = u32::from_le_bytes(take(&mut cursor, 4)?.try_into().unwrap());
                    let plan_idx = if raw_plan == u32::MAX {
                        None
                    } else {
                        Some(raw_plan)
                    };
                    let mut arch_dig = [0u8; 32];
                    arch_dig.copy_from_slice(take(&mut cursor, 32)?);
                    let mut post_dig = [0u8; 32];
                    post_dig.copy_from_slice(take(&mut cursor, 32)?);
                    (plan_idx, arch_dig, post_dig)
                } else {
                    let mut dig = [0u8; 32];
                    dig.copy_from_slice(take(&mut cursor, 32)?);
                    (None, dig, dig)
                };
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
                relocation_plan_index,
                archive_body_digest,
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
            relocation_plans,
            entries,
        })
    }

    /// Compact a compiled project [`VbcModule`] against an immutable `.vbca`
    /// archive using direct zero-copy links for byte-identical bodies only.
    pub fn compact_module(
        module: &mut VbcModule,
        archive_bytes: &[u8],
        archive: &VbcArchive,
    ) -> Result<(Self, BodyLinkCompactionReport), BodyLinkError> {
        Self::compact_module_inner(module, archive_bytes, archive, false)
    }

    /// Compact a compiled project [`VbcModule`] against an immutable `.vbca`
    /// archive using BOTH direct zero-copy links AND checked per-member
    /// [`MemberRelocationPlan`]s for relocated stdlib bodies.
    pub fn compact_module_relocated(
        module: &mut VbcModule,
        archive_bytes: &[u8],
        archive: &VbcArchive,
    ) -> Result<(Self, BodyLinkCompactionReport), BodyLinkError> {
        Self::compact_module_inner(module, archive_bytes, archive, true)
    }

    fn compact_module_inner(
        module: &mut VbcModule,
        archive_bytes: &[u8],
        archive: &VbcArchive,
        enable_relocations: bool,
    ) -> Result<(Self, BodyLinkCompactionReport), BodyLinkError> {
        let identity = ArchiveIdentity::from_archive_bytes(archive_bytes)?;
        // Check the old bindings before moving the bytecode or changing a
        // descriptor. A missing local body must not hide stale evidence.
        module
            .typed_facts
            .verify_against(module)
            .map_err(|e| BodyLinkError::MalformedTable(e.to_string().into()))?;

        #[derive(Clone)]
        struct Candidate {
            member_name: Text,
            member_index: u32,
            member_content_hash: u64,
            archive_function_id: FunctionId,
            bytecode_offset: u32,
            bytecode_length: u32,
            raw_digest: [u8; 32],
            raw_bytes: Vec<u8>,
        }

        let mut exact_catalog: Map<([u8; 32], u16, u16), Candidate> = Map::new();
        let mut structural_catalog: Map<StructuralCandidateKey, Option<Candidate>> = Map::new();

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
                let Ok(param_count) = u16::try_from(f.params.len()) else {
                    continue;
                };
                let digest = *blake3::hash(slice).as_bytes();
                let cand = Candidate {
                    member_name: Text::from(entry.name.as_str()),
                    member_index: member_idx as u32,
                    member_content_hash: entry.content_hash,
                    archive_function_id: f.id,
                    bytecode_offset: f.bytecode_offset,
                    bytecode_length: f.bytecode_length,
                    raw_digest: digest,
                    raw_bytes: if enable_relocations {
                        slice.to_vec()
                    } else {
                        Vec::new()
                    },
                };
                let exact_key = (digest, f.register_count, param_count);
                exact_catalog.entry(exact_key).or_insert_with(|| cand.clone());

                if enable_relocations
                    && let Some(skey) = structural_candidate_key(&member, f)
                {
                    structural_catalog
                        .entry(skey)
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some(cand));
                }
            }
        }

        let before_bytes = module.bytecode.len();
        // Pre-compute structural candidate keys before borrowing `module.functions` mutably.
        let proj_struct_keys: Vec<Option<StructuralCandidateKey>> = if enable_relocations {
            module
                .functions
                .iter()
                .map(|f| structural_candidate_key(module, f))
                .collect()
        } else {
            Vec::new()
        };

        let old_bytecode = std::mem::take(&mut module.bytecode);
        let mut new_bytecode = Vec::new();
        let mut entries = List::new();
        let mut member_namespaces: Map<u32, (u64, PoolNamespace)> = Map::new();
        let mut member_plan_slots: Map<u32, u32> = Map::new();
        let mut pending_relocated_entries: Vec<(usize, u32)> = Vec::new();

        let mut identical_functions = 0usize;
        let mut identical_bytes = 0usize;
        let mut relocated_functions = 0usize;
        let mut relocated_bytes = 0usize;
        let mut local_functions = 0usize;
        let mut local_bytes = 0usize;

        for (idx, f) in module.functions.iter_mut().enumerate() {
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
            let param_count = f.params.len() as u16;
            let digest = *blake3::hash(slice).as_bytes();
            let exact_key = (digest, f.register_count, param_count);
            if let Some(cand) = exact_catalog.get(&exact_key) {
                entries.push(BodyLinkEntry {
                    local_function_id: f.id,
                    member_name: cand.member_name.clone(),
                    member_index: cand.member_index,
                    member_content_hash: cand.member_content_hash,
                    archive_function_id: cand.archive_function_id,
                    bytecode_offset: cand.bytecode_offset,
                    bytecode_length: cand.bytecode_length,
                    register_count: f.register_count,
                    param_count,
                    relocation_plan_index: None,
                    archive_body_digest: cand.raw_digest,
                    body_digest: digest,
                });
                f.bytecode_offset = 0;
                f.bytecode_length = 0;
                identical_functions += 1;
                identical_bytes += slice.len();
                continue;
            }

            if enable_relocations
                && let Some(skey) = proj_struct_keys.get(idx).and_then(|k| k.as_ref())
                && let Some(Some(cand)) = structural_catalog.get(skey)
            {
                let (_, ns) = member_namespaces
                    .entry(cand.member_index)
                    .or_insert_with(|| (cand.member_content_hash, PoolNamespace::default()));
                if ns.infer_and_verify(&cand.raw_bytes, slice) {
                    let entry_pos = entries.len();
                    entries.push(BodyLinkEntry {
                        local_function_id: f.id,
                        member_name: cand.member_name.clone(),
                        member_index: cand.member_index,
                        member_content_hash: cand.member_content_hash,
                        archive_function_id: cand.archive_function_id,
                        bytecode_offset: cand.bytecode_offset,
                        bytecode_length: cand.bytecode_length,
                        register_count: f.register_count,
                        param_count,
                        relocation_plan_index: None, // filled below once sorted plans are built
                        archive_body_digest: cand.raw_digest,
                        body_digest: digest,
                    });
                    pending_relocated_entries.push((entry_pos, cand.member_index));
                    f.bytecode_offset = 0;
                    f.bytecode_length = 0;
                    relocated_functions += 1;
                    relocated_bytes += slice.len();
                    continue;
                }
            }

            let new_off = new_bytecode.len() as u32;
            new_bytecode.extend_from_slice(slice);
            f.bytecode_offset = new_off;
            local_functions += 1;
            local_bytes += slice.len();
        }

        // Materialize deterministic sorted per-member relocation plans.
        let mut sorted_members: Vec<u32> = member_namespaces.keys().copied().collect();
        sorted_members.sort_unstable();
        let mut relocation_plans = List::new();
        for member_index in sorted_members {
            let (member_content_hash, ns) = member_namespaces
                .get(&member_index)
                .expect("member key present");
            let bindings = ns.to_sorted_changed_bindings();
            let plan_idx = relocation_plans.len() as u32;
            relocation_plans.push(MemberRelocationPlan {
                member_index,
                member_content_hash: *member_content_hash,
                bindings,
            });
            member_plan_slots.insert(member_index, plan_idx);
        }
        for (entry_pos, member_index) in pending_relocated_entries {
            let plan_idx = member_plan_slots[&member_index];
            entries[entry_pos].relocation_plan_index = Some(plan_idx);
        }

        let after_bytes = new_bytecode.len();
        module.bytecode = new_bytecode;

        if !entries.is_empty() && !module.typed_facts.is_empty() {
            // VBLN verifies linked bodies separately. Their callers may still
            // have identical bytes but different transitive guarantees.
            // Reuse the ordinary analysis and intersect with the input so a
            // sparse or conservative table cannot gain new authority.
            use crate::typed_facts::TypedExecutionFacts;
            let local = TypedExecutionFacts::derive_for_module(module);
            let mut kept = TypedExecutionFacts::new();
            for function in &module.functions {
                let id = function.id;
                let (Some(old), Some(now)) = (module.typed_facts.get(id), local.get(id)) else {
                    continue;
                };
                if old.bytecode_digest != now.bytecode_digest
                    || old.param_reps != now.param_reps
                    || old.param_ownership != now.param_ownership
                    || old.return_rep != now.return_rep
                    || old.return_ownership != now.return_ownership
                {
                    continue;
                }
                let mut fact = old.clone();
                fact.pure_no_alloc &= now.pure_no_alloc;
                fact.may_throw |= now.may_throw;
                kept.insert(fact)
                    .map_err(|e| BodyLinkError::MalformedTable(e.to_string().into()))?;
            }
            module.typed_facts = kept;
            module.header.flags.set(
                crate::format::VbcFlags::HAS_TYPED_FACTS,
                !module.typed_facts.is_empty(),
            );
        }

        let table = Self {
            identity,
            relocation_plans,
            entries,
        };
        let wire_bytes = table.to_bytes().len();
        let report = BodyLinkCompactionReport {
            before_bytes,
            after_bytes,
            linked_bytes: identical_bytes + relocated_bytes,
            local_bytes,
            linked_functions: identical_functions + relocated_functions,
            local_functions,
            identical_functions,
            identical_bytes,
            relocated_functions,
            relocated_bytes,
            wire_table_bytes: wire_bytes,
        };
        Ok((table, report))
    }
}

/// Exact before/after byte & function ownership accounting for [`ArchiveBodyLinkTable::compact_module`]
/// and [`ArchiveBodyLinkTable::compact_module_relocated`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BodyLinkCompactionReport {
    pub before_bytes: usize,
    pub after_bytes: usize,
    pub linked_bytes: usize,
    pub local_bytes: usize,
    pub linked_functions: usize,
    pub local_functions: usize,
    pub identical_functions: usize,
    pub identical_bytes: usize,
    pub relocated_functions: usize,
    pub relocated_bytes: usize,
    pub wire_table_bytes: usize,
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
