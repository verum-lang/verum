//! Sound per-module `.vbcm` cache for parallel stdlib bootstrap (T5581).
//!
//! Each compiled stdlib module is stored as an atomic, MAC-protected envelope
//! containing:
//! - magic + version (`VBCM\x00\x02`)
//! - 32-byte `blake3` cache key
//! - 8-byte `member_hash` of the uncompressed archive member
//! - 4-byte function count
//! - length-prefixed module dependency name list
//! - length-prefixed `UnavailableOperation` roster
//! - length-prefixed zstd-compressed (`DEFAULT_COMPRESSION_LEVEL`)
//!   `serialize_archive_member(&VbcModule)` bytes
//! - trailing 32-byte `blake3` integrity MAC over the preceding bytes
//!
//! Storing the zstd-compressed payload keeps the cache ~55× smaller on disk
//! (~70 MB vs ~4.5 GB) and lets Step-4 workers drop full `VbcModule` trees
//! immediately after packing/validating so peak memory stays bounded even on
//! 16-thread warm runs.
//!
//! On load, the integrity MAC, key equality, member hash, and
//! `verum_vbc::deserialize::deserialize_archive_member_validated` must all
//! succeed; any corruption, truncation, or schema mismatch degrades cleanly
//! to a cache miss and recompiles the module.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result};
use verum_ast::cfg::TargetConfig;
use verum_common::{List, Text};
use verum_modules::ModuleRegistry;
use verum_vbc::VbcModule;
use verum_vbc::codegen::{
    BlanketImpl, FunctionInfo, FunctionRegistry, ProtocolInfo, context::UnavailableOperation,
};

use crate::core_compiler::{CoreConfig, StdlibModule};
use crate::language_features::LanguageFeatures;

const VBCM_MAGIC: &[u8; 6] = b"VBCM\x00\x02";
const VBCM_DOMAIN: &[u8] = b"verum-vbcm-v4";
static TEMP_NONCE: AtomicU64 = AtomicU64::new(0);

/// Compact, archive-ready payload for a compiled stdlib module (~100 KB
/// zstd-compressed instead of ~20 MB live `VbcModule` + ~7.5 MB uncompressed
/// bytes), directly consumable by `ArchiveBuilder::add_precompressed_module_data`.
#[derive(Debug, Clone)]
pub(crate) struct PrecompressedArchiveMember {
    pub compressed_data: Vec<u8>,
    pub content_hash: u64,
    pub dependencies: Vec<String>,
    pub func_count: usize,
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_bytes(h: &mut blake3::Hasher, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

fn hash_opt_str(h: &mut blake3::Hasher, s: Option<&str>) {
    match s {
        Some(val) => {
            h.update(&[1]);
            hash_str(h, val);
        }
        None => {
            h.update(&[0]);
        }
    }
}

fn hash_bool(h: &mut blake3::Hasher, b: bool) {
    h.update(&[u8::from(b)]);
}

fn hash_u32(h: &mut blake3::Hasher, v: u32) {
    h.update(&v.to_le_bytes());
}

fn hash_u64(h: &mut blake3::Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}

fn hash_type_ref(h: &mut blake3::Hasher, ty: &verum_vbc::types::TypeRef) {
    if let Ok(bytes) = bincode::serialize(ty) {
        hash_bytes(h, &bytes);
    } else {
        let dbg = format!("{ty:?}");
        hash_str(h, &dbg);
    }
}

fn hash_function_info(h: &mut blake3::Hasher, info: &FunctionInfo) {
    hash_bool(h, info.has_source_body);
    hash_opt_str(h, info.foreign_declaration.as_deref());
    match &info.callable_signature {
        Some(sig) => {
            h.update(&[1]);
            hash_type_ref(h, sig);
        }
        None => {
            h.update(&[0]);
        }
    }
    hash_u32(h, info.id.0);
    hash_u64(h, info.param_count as u64);
    hash_u64(h, info.param_names.len() as u64);
    for p in &info.param_names {
        hash_str(h, p);
    }
    hash_u64(h, info.param_type_names.len() as u64);
    for p in &info.param_type_names {
        hash_str(h, p);
    }
    hash_bool(h, info.is_async);
    hash_bool(h, info.is_generator);
    hash_u64(h, info.contexts.len() as u64);
    for c in &info.contexts {
        hash_str(h, c);
    }
    match &info.return_type {
        Some(ty) => {
            h.update(&[1]);
            hash_type_ref(h, ty);
        }
        None => {
            h.update(&[0]);
        }
    }
    match &info.yield_type {
        Some(ty) => {
            h.update(&[1]);
            hash_type_ref(h, ty);
        }
        None => {
            h.update(&[0]);
        }
    }
    hash_opt_str(h, info.intrinsic_name.as_deref());
    match info.variant_tag {
        Some(tag) => {
            h.update(&[1]);
            hash_u32(h, tag);
        }
        None => {
            h.update(&[0]);
        }
    }
    hash_opt_str(h, info.parent_type_name.as_deref());
    match &info.variant_payload_types {
        Some(payloads) => {
            h.update(&[1]);
            hash_u64(h, payloads.len() as u64);
            for p in payloads {
                hash_str(h, p);
            }
        }
        None => {
            h.update(&[0]);
        }
    }
    hash_bool(h, info.is_partial_pattern);
    hash_bool(h, info.takes_self_mut_ref);
    hash_opt_str(h, info.return_type_name.as_deref());
    match &info.return_type_inner {
        Some(inner) => {
            h.update(&[1]);
            hash_u64(h, inner.len() as u64);
            for s in inner {
                hash_str(h, s);
            }
        }
        None => {
            h.update(&[0]);
        }
    }
    hash_bool(h, info.is_const);
    hash_bool(h, info.is_transparent_wrapper);
    hash_u64(h, info.param_closure_return_type_names.len() as u64);
    for c in &info.param_closure_return_type_names {
        hash_opt_str(h, c.as_deref());
    }
    hash_u64(h, info.type_param_ids.len() as u64);
    for id in &info.type_param_ids {
        hash_u32(h, id.0 as u32);
    }
    hash_u64(h, info.explicit_type_param_ids.len() as u64);
    for id in &info.explicit_type_param_ids {
        match id {
            Some(v) => {
                h.update(&[1]);
                hash_u32(h, v.0 as u32);
            }
            None => {
                h.update(&[0]);
            }
        }
    }
}

/// Compute a deterministic digest over the frozen Step-4 declaration snapshot,
/// compiler producer identity, target config, validation mode, and feature knobs.
#[allow(clippy::too_many_arguments)]
pub(super) fn compute_snapshot_digest(
    declaration_interfaces: &[VbcModule],
    fn_registry: &FunctionRegistry,
    protocols: &HashMap<String, ProtocolInfo>,
    type_layouts: &HashMap<String, Vec<String>>,
    type_field_names: &HashMap<(String, String), String>,
    type_aliases: &HashMap<String, String>,
    transparent_newtypes: &HashSet<String>,
    blanket_impls: &[BlanketImpl],
    module_registry: &ModuleRegistry,
    config: &CoreConfig,
    target: &TargetConfig,
    layout: Option<verum_vbc::target_layout::TargetLayout>,
    validation_mode: &str,
    language_features: &LanguageFeatures,
) -> Result<blake3::Hash> {
    let mut h = blake3::Hasher::new();
    hash_bytes(&mut h, VBCM_DOMAIN);
    hash_u32(&mut h, verum_vbc::format::VERSION_MAJOR as u32);
    hash_u32(&mut h, verum_vbc::format::VERSION_MINOR as u32);
    hash_str(&mut h, env!("VERUM_BAKE_PRODUCER"));

    // Target configuration (deterministic order).
    hash_str(&mut h, target.target_os.as_str());
    hash_str(&mut h, target.target_arch.as_str());
    hash_str(&mut h, target.target_family.as_str());
    hash_str(&mut h, target.target_pointer_width.as_str());
    // Identical pointer widths do not imply identical aggregate, scalar or
    // program-pointer alignment. A portable producer has an explicit ABI too.
    hash_bool(&mut h, layout.is_some());
    if let Some(layout) = layout {
        for value in layout.cache_key() {
            h.update(&value.to_le_bytes());
        }
    }
    hash_str(&mut h, target.target_endian.as_str());
    hash_str(&mut h, target.target_env.as_str());
    hash_str(&mut h, target.target_vendor.as_str());
    hash_bool(&mut h, target.test);
    hash_bool(&mut h, target.debug_assertions);
    let mut features: Vec<&str> = target.features.iter().map(Text::as_str).collect();
    features.sort_unstable();
    hash_u64(&mut h, features.len() as u64);
    for f in features {
        hash_str(&mut h, f);
    }
    let custom: BTreeMap<&str, &str> = target
        .custom
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    hash_u64(&mut h, custom.len() as u64);
    for (k, v) in custom {
        hash_str(&mut h, k);
        hash_str(&mut h, v);
    }

    // Compilation & validation knobs.
    h.update(&[config.optimization_level]);
    hash_bool(&mut h, config.debug_info);
    hash_bool(&mut h, config.source_maps);
    hash_str(&mut h, validation_mode);
    hash_bool(&mut h, std::env::var_os("VERUM_NO_CANONICAL_WRITER").is_some());
    hash_opt_str(&mut h, std::env::var("VERUM_META_ENGINE").ok().as_deref());
    // Language features (deterministic Debug formatting covers all bool/Text/u32 fields).
    let features_repr = format!("{language_features:?}");
    hash_str(&mut h, &features_repr);

    // Declaration interfaces (already canonical archive-member serialization).
    hash_u64(&mut h, declaration_interfaces.len() as u64);
    for iface in declaration_interfaces {
        let member_bytes = verum_vbc::serialize::serialize_archive_member(iface)
            .context("serializing declaration interface for snapshot digest")?;
        hash_bytes(&mut h, &member_bytes);
    }

    // Frozen FunctionRegistry (sorted by key).
    let mut fn_entries: Vec<(&str, &FunctionInfo)> =
        fn_registry.iter().map(|(k, v)| (k.as_str(), v)).collect();
    fn_entries.sort_unstable_by_key(|(k, _)| *k);
    hash_u64(&mut h, fn_entries.len() as u64);
    for (name, info) in fn_entries {
        hash_str(&mut h, name);
        hash_function_info(&mut h, info);
    }

    // Frozen ProtocolInfo map (sorted by key).
    let mut proto_entries: Vec<(&str, &ProtocolInfo)> =
        protocols.iter().map(|(k, v)| (k.as_str(), v)).collect();
    proto_entries.sort_unstable_by_key(|(k, _)| *k);
    hash_u64(&mut h, proto_entries.len() as u64);
    for (name, proto) in proto_entries {
        hash_str(&mut h, name);
        hash_str(&mut h, &proto.name);
        hash_str(&mut h, &proto.source_module);
        verum_modules::hash_span_insensitive(&mut h, proto.generics.as_ref());
        verum_modules::hash_span_insensitive(&mut h, proto.super_protocols.as_ref());
        let mut defaults: Vec<(&str, &verum_ast::FunctionDecl)> = proto
            .default_methods
            .iter()
            .map(|(k, v)| (k.as_str(), v))
            .collect();
        defaults.sort_unstable_by_key(|(k, _)| *k);
        hash_u64(&mut h, defaults.len() as u64);
        for (mname, mdecl) in defaults {
            hash_str(&mut h, mname);
            verum_modules::hash_span_insensitive(&mut h, mdecl);
        }
    }

    // Frozen type layouts, field names, aliases, transparent newtypes, blankets.
    let layouts: BTreeMap<&str, &Vec<String>> = type_layouts
        .iter()
        .map(|(k, v)| (k.as_str(), v))
        .collect();
    hash_u64(&mut h, layouts.len() as u64);
    for (k, fields) in layouts {
        hash_str(&mut h, k);
        hash_u64(&mut h, fields.len() as u64);
        for f in fields {
            hash_str(&mut h, f);
        }
    }

    let field_names: BTreeMap<(&str, &str), &str> = type_field_names
        .iter()
        .map(|((t, f), ty)| ((t.as_str(), f.as_str()), ty.as_str()))
        .collect();
    hash_u64(&mut h, field_names.len() as u64);
    for ((t, f), ty) in field_names {
        hash_str(&mut h, t);
        hash_str(&mut h, f);
        hash_str(&mut h, ty);
    }

    let aliases: BTreeMap<&str, &str> = type_aliases
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    hash_u64(&mut h, aliases.len() as u64);
    for (k, v) in aliases {
        hash_str(&mut h, k);
        hash_str(&mut h, v);
    }

    let newtypes: BTreeSet<&str> = transparent_newtypes.iter().map(String::as_str).collect();
    hash_u64(&mut h, newtypes.len() as u64);
    for n in newtypes {
        hash_str(&mut h, n);
    }

    hash_u64(&mut h, blanket_impls.len() as u64);
    for b in blanket_impls {
        hash_str(&mut h, &b.base_protocol);
        hash_str(&mut h, &b.derived_protocol);
        hash_str(&mut h, &b.receiver_parameter);
        hash_opt_str(&mut h, b.source_module.as_deref());
        let explicit: BTreeSet<&str> = b.explicit_methods.iter().map(String::as_str).collect();
        hash_u64(&mut h, explicit.len() as u64);
        for m in explicit {
            hash_str(&mut h, m);
        }
        verum_modules::hash_span_insensitive(&mut h, b.prerequisite.as_ref());
        verum_modules::hash_span_insensitive(&mut h, b.declaration.as_ref());
    }

    // Frozen ModuleRegistry public export tables (sorted by ModulePath).
    let mut mod_exports: Vec<(String, Vec<(String, String)>)> = module_registry
        .all_modules()
        .map(|(_, info)| {
            let path = info.path.to_string();
            let mut exps: Vec<(String, String)> = info
                .exports
                .all_exports()
                .map(|(k, item)| {
                    (
                        k.to_string(),
                        format!(
                            "{:?}:{:?}:{:?}:{:?}",
                            item.kind, item.visibility, item.source_module, item.original_name
                        ),
                    )
                })
                .collect();
            exps.sort_unstable();
            (path, exps)
        })
        .collect();
    mod_exports.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    hash_u64(&mut h, mod_exports.len() as u64);
    for (path, exps) in mod_exports {
        hash_str(&mut h, &path);
        hash_u64(&mut h, exps.len() as u64);
        for (k, desc) in exps {
            hash_str(&mut h, &k);
            hash_str(&mut h, &desc);
        }
    }

    Ok(h.finalize())
}

/// Normalize a source path against `stdlib_root` so ephemeral staging
/// directories (`stage.path()`) never poison `.vbcm` cache keys.
fn normalized_rel_path(path: &Path, stdlib_root: &Path) -> String {
    path.strip_prefix(stdlib_root)
        .unwrap_or_else(|_| path.file_name().map(Path::new).unwrap_or(path))
        .to_string_lossy()
        .replace('\\', "/")
}

/// Compute a sound per-module cache key combining `snapshot_digest`,
/// deterministic `module_idx` (locks the per-unit Stage-5 sub-band),
/// module dependencies, normalized source paths, and materialized ASTs.
pub(super) fn compute_module_cache_key(
    snapshot_digest: &blake3::Hash,
    module: &StdlibModule,
    files: &[(&str, &Path, &verum_ast::Module, Option<&[u8]>)],
    stdlib_root: &Path,
    module_idx: usize,
) -> Result<blake3::Hash> {
    let mut h = blake3::Hasher::new();
    hash_bytes(&mut h, VBCM_DOMAIN);
    h.update(snapshot_digest.as_bytes());
    hash_u32(&mut h, module_idx as u32);
    hash_str(&mut h, &module.name);

    let mut deps: Vec<&str> = module.dependencies.iter().map(String::as_str).collect();
    deps.sort_unstable();
    hash_u64(&mut h, deps.len() as u64);
    for d in deps {
        hash_str(&mut h, d);
    }

    hash_u64(&mut h, files.len() as u64);
    for (owner, path, ast, raw_source) in files {
        hash_str(&mut h, owner);
        let rel = normalized_rel_path(path, stdlib_root);
        hash_str(&mut h, &rel);
        if let Some(src) = raw_source {
            hash_bytes(&mut h, src);
        } else {
            hash_u64(&mut h, 0);
        }
        // Hash the post-target-selection, post-@derive, post-@const-lowering AST
        // so cross-module @const materializations always invalidate cleanly.
        let ast_bytes = bincode::serialize(ast)
            .with_context(|| format!("serializing AST for module cache key ({owner})"))?;
        hash_bytes(&mut h, &ast_bytes);
    }

    Ok(h.finalize())
}

fn cache_file_path(cache_dir: &Path, key: &blake3::Hash) -> std::path::PathBuf {
    let hex = key.to_hex();
    cache_dir.join(format!("{hex}.vbcm"))
}

fn encode_unavailable(ops: &List<UnavailableOperation>) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(ops.len() as u32).to_le_bytes());
    for op in ops {
        let m = op.module.as_bytes();
        out.extend_from_slice(&(m.len() as u32).to_le_bytes());
        out.extend_from_slice(m);
        out.extend_from_slice(&op.offset.to_le_bytes());
        let o = op.operation.as_bytes();
        out.extend_from_slice(&(o.len() as u32).to_le_bytes());
        out.extend_from_slice(o);
        let f = op.function.as_bytes();
        out.extend_from_slice(&(f.len() as u32).to_le_bytes());
        out.extend_from_slice(f);
    }
    out
}

fn decode_unavailable(mut data: &[u8]) -> Option<List<UnavailableOperation>> {
    let read_u32 = |buf: &mut &[u8]| -> Option<u32> {
        if buf.len() < 4 {
            return None;
        }
        let val = u32::from_le_bytes(buf[..4].try_into().ok()?);
        *buf = &buf[4..];
        Some(val)
    };
    let read_text = |buf: &mut &[u8]| -> Option<Text> {
        let len = read_u32(buf)? as usize;
        if buf.len() < len {
            return None;
        }
        let s = std::str::from_utf8(&buf[..len]).ok()?;
        *buf = &buf[len..];
        Some(Text::from(s))
    };

    let count = read_u32(&mut data)? as usize;
    let mut ops = List::with_capacity(count);
    for _ in 0..count {
        let module = read_text(&mut data)?;
        let offset = read_u32(&mut data)?;
        let operation = read_text(&mut data)?;
        let function = read_text(&mut data)?;
        ops.push(UnavailableOperation {
            module,
            offset,
            operation,
            function,
        });
    }
    if !data.is_empty() {
        return None;
    }
    Some(ops)
}

fn encode_deps(deps: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(deps.len() as u32).to_le_bytes());
    for d in deps {
        let b = d.as_bytes();
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    }
    out
}

fn decode_deps(mut data: &[u8]) -> Option<Vec<String>> {
    let read_u32 = |buf: &mut &[u8]| -> Option<u32> {
        if buf.len() < 4 {
            return None;
        }
        let val = u32::from_le_bytes(buf[..4].try_into().ok()?);
        *buf = &buf[4..];
        Some(val)
    };
    let count = read_u32(&mut data)? as usize;
    let mut deps = Vec::with_capacity(count);
    for _ in 0..count {
        let len = read_u32(&mut data)? as usize;
        if data.len() < len {
            return None;
        }
        let s = std::str::from_utf8(&data[..len]).ok()?;
        data = &data[len..];
        deps.push(s.to_owned());
    }
    if !data.is_empty() {
        return None;
    }
    Some(deps)
}

/// Serialize, hash, and zstd-compress a compiled stdlib `VbcModule` into a
/// compact archive-ready payload so the worker can immediately drop the full
/// `VbcModule` and uncompressed bytes.
pub(super) fn pack_archive_member(module: &VbcModule) -> Result<PrecompressedArchiveMember> {
    let dependencies: Vec<String> = module
        .dependencies
        .iter()
        .map(|dep| {
            module
                .get_string(dep.name)
                .map(str::to_owned)
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "module {} has an invalid dependency string index {:?}",
                        module.name,
                        dep.name
                    )
                })
        })
        .collect::<Result<Vec<_>>>()?;
    let member_bytes = verum_vbc::serialize::serialize_archive_member(module)
        .context("serializing archive member for stdlib bootstrap")?;
    let content_hash = verum_vbc::archive::member_hash(&member_bytes);
    let compressed_data = verum_vbc::archive::compress_data(
        &member_bytes,
        verum_vbc::archive::DEFAULT_COMPRESSION_LEVEL,
    )
    .context("compressing archive member for stdlib bootstrap")?;
    drop(member_bytes);
    Ok(PrecompressedArchiveMember {
        compressed_data,
        content_hash,
        dependencies,
        func_count: module.functions.len(),
    })
}

/// Attempt to load and fully validate a cached `.vbcm` archive member.
/// When `retain_module` is `false`, the validated `VbcModule` and uncompressed
/// bytes are dropped immediately after verification so peak RSS stays bounded.
/// Returns `None` on cache miss or any integrity / validation failure.
pub(super) fn load_cached_module(
    cache_dir: &Path,
    key: &blake3::Hash,
    retain_module: bool,
) -> Option<(
    Option<Arc<VbcModule>>,
    PrecompressedArchiveMember,
    List<UnavailableOperation>,
)> {
    let path = cache_file_path(cache_dir, key);
    let raw = std::fs::read(&path).ok()?;
    // Minimum envelope: magic(6) + key(32) + hash(8) + funcs(4) + deps_len(4) + unavail_len(4) + comp_len(4) + mac(32)
    if raw.len() < VBCM_MAGIC.len() + 32 + 8 + 4 + 4 + 4 + 4 + 32 {
        return None;
    }
    let payload_end = raw.len() - 32;
    let expected_mac = blake3::hash(&raw[..payload_end]);
    if expected_mac.as_bytes() != &raw[payload_end..] {
        return None;
    }

    let mut pos = 0usize;
    if &raw[pos..pos + VBCM_MAGIC.len()] != VBCM_MAGIC {
        return None;
    }
    pos += VBCM_MAGIC.len();

    if &raw[pos..pos + 32] != key.as_bytes() {
        return None;
    }
    pos += 32;

    let content_hash = u64::from_le_bytes(raw[pos..pos + 8].try_into().ok()?);
    pos += 8;

    let func_count = u32::from_le_bytes(raw[pos..pos + 4].try_into().ok()?) as usize;
    pos += 4;

    let deps_len = u32::from_le_bytes(raw[pos..pos + 4].try_into().ok()?) as usize;
    pos += 4;
    if pos + deps_len + 4 > payload_end {
        return None;
    }
    let dependencies = decode_deps(&raw[pos..pos + deps_len])?;
    pos += deps_len;

    let unavail_len = u32::from_le_bytes(raw[pos..pos + 4].try_into().ok()?) as usize;
    pos += 4;
    if pos + unavail_len + 4 > payload_end {
        return None;
    }
    let unavailable = decode_unavailable(&raw[pos..pos + unavail_len])?;
    pos += unavail_len;

    let comp_len = u32::from_le_bytes(raw[pos..pos + 4].try_into().ok()?) as usize;
    pos += 4;
    if pos + comp_len != payload_end {
        return None;
    }
    let compressed_data = raw[pos..pos + comp_len].to_vec();
    drop(raw);

    let member_bytes = verum_vbc::archive::decompress_data(&compressed_data).ok()?;
    if verum_vbc::archive::member_hash(&member_bytes) != content_hash {
        return None;
    }
    let module = verum_vbc::deserialize::deserialize_archive_member_validated(&member_bytes).ok()?;
    drop(member_bytes);
    if module.functions.len() != func_count {
        return None;
    }
    let retained = retain_module.then(|| Arc::new(module));
    Some((
        retained,
        PrecompressedArchiveMember {
            compressed_data,
            content_hash,
            dependencies,
            func_count,
        },
        unavailable,
    ))
}

/// Persist a precompressed `.vbcm` envelope atomically (temp file + rename).
pub(super) fn persist_cached_member(
    cache_dir: &Path,
    key: &blake3::Hash,
    member: &PrecompressedArchiveMember,
    unavailable: &List<UnavailableOperation>,
) {
    let deps_bytes = encode_deps(&member.dependencies);
    let unavail_bytes = encode_unavailable(unavailable);
    let mut envelope = Vec::with_capacity(
        VBCM_MAGIC.len()
            + 32
            + 8
            + 4
            + 4
            + deps_bytes.len()
            + 4
            + unavail_bytes.len()
            + 4
            + member.compressed_data.len()
            + 32,
    );
    envelope.extend_from_slice(VBCM_MAGIC);
    envelope.extend_from_slice(key.as_bytes());
    envelope.extend_from_slice(&member.content_hash.to_le_bytes());
    envelope.extend_from_slice(&(member.func_count as u32).to_le_bytes());
    envelope.extend_from_slice(&(deps_bytes.len() as u32).to_le_bytes());
    envelope.extend_from_slice(&deps_bytes);
    envelope.extend_from_slice(&(unavail_bytes.len() as u32).to_le_bytes());
    envelope.extend_from_slice(&unavail_bytes);
    envelope.extend_from_slice(&(member.compressed_data.len() as u32).to_le_bytes());
    envelope.extend_from_slice(&member.compressed_data);
    let mac = blake3::hash(&envelope);
    envelope.extend_from_slice(mac.as_bytes());

    if std::fs::create_dir_all(cache_dir).is_ok() {
        let final_path = cache_file_path(cache_dir, key);
        let nonce = TEMP_NONCE.fetch_add(1, Ordering::Relaxed);
        let tmp_path = cache_dir.join(format!(
            ".{}.{}.{}.vbcm.tmp",
            key.to_hex(),
            std::process::id(),
            nonce
        ));
        if std::fs::write(&tmp_path, &envelope).is_ok() {
            if std::fs::rename(&tmp_path, &final_path).is_err() {
                let _ = std::fs::remove_file(&tmp_path);
            }
        } else {
            let _ = std::fs::remove_file(&tmp_path);
        }
    }
}

/// Pack `module` into a zstd-compressed archive member, persist the `.vbcm`
/// envelope atomically, and return the compact `PrecompressedArchiveMember`.
pub(super) fn store_cached_module(
    cache_dir: &Path,
    key: &blake3::Hash,
    module: &VbcModule,
    unavailable: &List<UnavailableOperation>,
) -> Result<PrecompressedArchiveMember> {
    let member = pack_archive_member(module)?;
    persist_cached_member(cache_dir, key, &member, unavailable);
    Ok(member)
}

#[cfg(test)]
#[path = "../../tests/bootstrap/stdlib_module_cache.rs"]
mod stdlib_module_cache_tests;
