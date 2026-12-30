//! High-level Rust intercepts for `core.io.file` and `core.io.fs`
//! operations.
//!
//! Mirrors the architecture of `shell_runtime.rs` (VBC-1): bypass the
//! libSystem FFI chain for open(2)/read(2)/write(2)/stat(2)/mkdir(2)/
//! unlink(2)/rename(2) syscalls and dispatch directly to `std::fs`
//! from the interpreter host process. See `shell_runtime.rs`
//! docstring for the full Tier-0 architectural rationale.
//!
//! # Functions intercepted
//!
//! ## `core.io.file.*` (Text paths)
//!
//!  * `read_to_string(path: &Text) -> IoResult<Text>` —
//!  `std::fs::read_to_string`.
//!  * `read(path: &Text) -> IoResult<List<Byte>>` —
//!  `std::fs::read`.
//!  * `write(path: &Text, contents: &Text) -> IoResult<()>` —
//!  `std::fs::write` with text contents.
//!  * `write_bytes(path: &Text, contents: &[Byte]) -> IoResult<()>` —
//!  `std::fs::write` with byte slice.
//!  * `exists(path: &Text) -> Bool` — `std::path::Path::exists`.
//!
//! ## `core.io.fs.*` (Path-typed paths — `Path` is `{ inner: Text }`)
//!
//!  * `exists(path: &Path) -> Bool`
//!  * `is_file(path: &Path) -> Bool`
//!  * `is_dir(path: &Path) -> Bool`
//!  * `is_symlink(path: &Path) -> Bool`
//!  * `create_dir(path: &Path) -> IoResult<()>` — `std::fs::create_dir`
//!  * `create_dir_all(path: &Path) -> IoResult<()>`
//!  * `remove_file(path: &Path) -> IoResult<()>`
//!  * `remove_dir(path: &Path) -> IoResult<()>`
//!  * `remove_dir_all(path: &Path) -> IoResult<()>`
//!  * `rename(from: &Path, to: &Path) -> IoResult<()>`
//!  * `copy(from: &Path, to: &Path) -> IoResult<Int>` — bytes copied.
//!  * `read(path: &Path) -> IoResult<List<Byte>>`
//!  * `read_to_string(path: &Path) -> IoResult<Text>`
//!  * `write(path: &Path, contents: &[Byte]) -> IoResult<()>`
//!  * `write_str(path: &Path, contents: &Text) -> IoResult<()>`
//!
//! Path-typed args (`&Path`) are unwrapped via [`extract_path_or_text_arg`]
//! which transparently handles BOTH bare `&Text` and `&Path` (the
//! one-field `{ inner: Text }` record produced by `Path.new(s)`).
//! This is what closes the script-mode crash where `fs.exists(&path)`
//! triggered an out-of-bounds register dereference inside the
//! libSystem FFI dispatch chain.
//!
//! # Marshaling
//!
//! `IoResult<T>` = `Result<T, StreamError>` where
//! `StreamError { kind: IoErrorKind, message: Maybe<Text> }`.
//! On Rust-side `std::io::Error`, the kind is mapped from
//! `ErrorKind::NotFound` / `PermissionDenied` / etc. to the
//! corresponding `IoErrorKind` variant; an OS-error message goes
//! into `message` (`Maybe.Some(text)`).
//!
//! # Permission gate
//!
//! Consults `PermissionScope::FileSystem` — a script declaring
//! `permissions = ["time"]` (no `fs`) is denied uniformly with the
//! libSystem open/read FFI gate.

use super::super::super::error::InterpreterResult;
use super::heap_helpers::{
    alloc_byte_list, alloc_record_n_fields, extract_text_arg, wrap_in_variant,
};
use super::string_helpers::{alloc_string_value, extract_string};
use crate::interpreter::heap;
use crate::interpreter::permission::{PermissionDecision, PermissionScope};
use crate::interpreter::state::InterpreterState;
use crate::module::{FunctionId, VbcModule};
use crate::types::{TypeId, TypeRef};
use crate::value::Value;
use verum_common::Maybe;

type FileOperation = fn(&mut InterpreterState, u16, u32) -> InterpreterResult<Maybe<Value>>;

// This is the dispatch table as well as the arity check. A miss must not
// even look at the argument window (which may be empty).
fn file_operation(name: &str, count: u8) -> Maybe<FileOperation> {
    Some(match (name, count) {
        ("read_to_string", 1) => intercept_read_to_string,
        ("read", 1) => intercept_read_bytes,
        ("write", 2) => intercept_write_dispatch,
        ("write_bytes", 2) => intercept_write_bytes,
        ("write_str", 2) => intercept_write_text,
        ("exists" | "path_exists", 1) => intercept_exists,
        ("is_file", 1) => |s, r, b| intercept_metadata_pred(s, r, b, MetaPred::File),
        ("is_dir", 1) => |s, r, b| intercept_metadata_pred(s, r, b, MetaPred::Dir),
        ("is_symlink", 1) => |s, r, b| intercept_metadata_pred(s, r, b, MetaPred::Symlink),
        ("metadata", 1) => |s, r, b| intercept_metadata(s, r, b, std::fs::metadata),
        ("symlink_metadata", 1) => |s, r, b| intercept_metadata(s, r, b, std::fs::symlink_metadata),
        ("file_size", 1) => intercept_file_size,
        // The shell builtins use the same path and permission checks.
        ("create_dir" | "mkdir", 1) => |s, r, b| intercept_unit_op(s, r, b, FsUnitOp::CreateDir),
        ("create_dir_all" | "mkdir_p", 1) => |s, r, b| intercept_unit_op(s, r, b, FsUnitOp::CreateDirAll),
        ("remove_file", 1) => |s, r, b| intercept_unit_op(s, r, b, FsUnitOp::RemoveFile),
        ("remove_dir", 1) => |s, r, b| intercept_unit_op(s, r, b, FsUnitOp::RemoveDir),
        ("remove_dir_all", 1) => |s, r, b| intercept_unit_op(s, r, b, FsUnitOp::RemoveDirAll),
        ("rm", 1) => |s, r, b| intercept_rm_smart(s, r, b, false),
        ("rm_rf", 1) => |s, r, b| intercept_rm_smart(s, r, b, true),
        ("rename" | "mv", 2) => intercept_rename,
        ("copy" | "cp", 2) => intercept_copy,
        ("which", 1) => intercept_which,
        ("command_exists", 1) => intercept_command_exists,
        _ => return None,
    })
}

// Checking a register-backed path is a real dereference. A cold probe must
// first establish that the selected declaration consumes a path. In
// particular, read(&Int) and File.write(&mut self, buf) belong to VBC.
fn declares_path(module: &VbcModule, id: FunctionId, qualifier: &str, count: u8) -> bool {
    let Some(f) = module.get_function(id) else {
        return false;
    };
    if f.id != id || f.params.len() != usize::from(count) {
        return false;
    }
    let owner = match f.origin_module {
        Some(origin) => module.get_string(origin),
        None => Some(match qualifier {
            "core.io.file" | "core.io.fs" => qualifier,
            "core.io.path.Path" | "core.io.path.PathBuf" => "core.io.path",
            _ => &module.name,
        }),
    };
    let path_method = matches!(qualifier, "Path" | "PathBuf" | "core.io.path.Path" | "core.io.path.PathBuf");
    let selected = match owner {
        Some("core.io.file" | "core.io.fs") => qualifier.is_empty() || Some(qualifier) == owner,
        Some("core.io.path") => path_method,
        Some("core.io") => qualifier.is_empty() || path_method || matches!(qualifier, "core.io.file" | "core.io.fs"),
        Some("core.shell" | "core.shell.builtins") => qualifier.is_empty(),
        _ => false,
    };
    if !selected || (!path_method && f.parent_type.is_some()) {
        return false;
    }
    let Some(first) = f.params.first() else {
        return false;
    };
    let ty = f.semantic_params.as_ref()
        .and_then(|params| params.first())
        .and_then(Option::as_ref)
        .unwrap_or(&first.type_ref);
    let ty = match ty {
        TypeRef::Reference { inner, .. } => inner.as_ref(),
        _ => ty,
    };
    match ty {
        TypeRef::Concrete(TypeId::TEXT) => true,
        // A cross-module parameter can be ABI-erased. Its declaration
        // retains the source type spelling.
        TypeRef::Concrete(TypeId::PTR) => matches!(
            module.get_string(first.type_name),
            Some("&Text" | "&Path" | "&PathBuf" | "&core.io.path.Path" | "&core.io.path.PathBuf")
        ) || path_method && module.get_string(first.type_name) == Some("&Self"),
        TypeRef::Concrete(id) => matches!(
            module.get_type(*id).and_then(|ty| module.get_string(ty.name)),
            Some("Path" | "PathBuf" | "core.io.path.Path" | "core.io.path.PathBuf")
        ),
        _ => false,
    }
}

/// Resolve the operation without reading through any argument. Once selected,
/// the usual path recognizer validates the actual carrier and propagates CBGR
/// errors, including a stale path in the caller's register window.
pub(super) fn resolve_call(
    module: &VbcModule,
    id: FunctionId,
    name: &str,
    count: u8,
) -> Maybe<FileOperation> {
    let (qualifier, bare) = name.rsplit_once('.').unwrap_or(("", name));
    let operation = file_operation(bare, count)?;
    declares_path(module, id, qualifier, count).then_some(operation)
}

pub(in super::super) fn try_intercept_file_runtime(
    state: &mut InterpreterState,
    func_id: FunctionId,
    func_name: &str,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let Some(operation) = resolve_call(&state.module, func_id, func_name, arg_count) else {
        return Ok(None);
    };
    if try_extract_path_arg(state, args_start_reg, caller_base)?.is_none() {
        return Ok(None);
    }
    operation(state, args_start_reg, caller_base)
}

#[derive(Copy, Clone)]
enum MetaPred {
    File,
    Dir,
    Symlink,
}

#[derive(Copy, Clone)]
enum FsUnitOp {
    CreateDir,
    CreateDirAll,
    RemoveFile,
    RemoveDir,
    RemoveDirAll,
}

// ============================================================================
// Per-function intercepts
// ============================================================================

fn intercept_read_to_string(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "read", &path) {
        return Ok(Some(denied));
    }
    match std::fs::read_to_string(&path) {
        Ok(s) => {
            let text = alloc_string_value(state, &s)?;
            let result = wrap_in_variant(state, "Result", 0, &[text])?;
            super::memory_collections::Locals::fresh_text_variant(state, result, text);
            Ok(Some(result))
        }
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_read_bytes(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    // T1134 — DECLINE RATHER THAN FAIL when the argument is not a path.
    //
    // `extract_path_arg` answers the empty string when the value is not
    // a path in any shape it knows, and warns on the way past (T0899:
    // a debug rendering must never become a filename). Proceeding from
    // there produced a `NotFound` for a call that was never about the
    // filesystem: a user's own
    //
    //     fn read(v: &List<Byte>) -> Int { v.len() }
    //
    // was swallowed by this intercept and answered
    // `Err({NotFound, No such file or directory})` — the declaration
    // never ran. The guard above admits any UNQUALIFIED name
    // (`func_name == bare`), which is exactly a user's top-level
    // function, so the name alone cannot tell the two apart.
    //
    // The path can: no `std::fs` call is satisfied by an empty
    // filename, so declining here cannot take away a read that works
    // today, and it hands the call back to the real body — which is
    // what should have happened.
    if path.is_empty() {
        return Ok(None);
    }
    if let Some(denied) = check_fs_permission(state, "read", &path) {
        return Ok(Some(denied));
    }
    match std::fs::read(&path) {
        Ok(bytes) => {
            let list = alloc_byte_list(state, &bytes)?;
            Ok(Some(wrap_in_variant(state, "Result", 0, &[list])?))
        }
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_write_text(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    let contents = extract_text_arg(state, args_start_reg + 1, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &path) {
        return Ok(Some(denied));
    }
    match std::fs::write(&path, contents.as_bytes()) {
        Ok(()) => {
            let unit = Value::unit();
            Ok(Some(wrap_in_variant(state, "Result", 0, &[unit])?))
        }
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_write_bytes(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    let bytes = extract_byte_list_arg(state, args_start_reg + 1, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &path) {
        return Ok(Some(denied));
    }
    match std::fs::write(&path, &bytes) {
        Ok(()) => {
            let unit = Value::unit();
            Ok(Some(wrap_in_variant(state, "Result", 0, &[unit])?))
        }
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_exists(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    let exists = std::path::Path::new(&path).exists();
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::DebugFs) {
        eprintln!("[path_exists] path='{}' exists={}", path, exists);
    }
    Ok(Some(Value::from_bool(exists)))
}

fn intercept_metadata_pred(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
    which: MetaPred,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    let p = std::path::Path::new(&path);
    let result = match which {
        MetaPred::File => p.is_file(),
        MetaPred::Dir => p.is_dir(),
        MetaPred::Symlink => std::fs::symlink_metadata(p)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false),
    };
    Ok(Some(Value::from_bool(result)))
}

fn intercept_unit_op(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
    op: FsUnitOp,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &path) {
        return Ok(Some(denied));
    }
    let p = std::path::Path::new(&path);
    let result = match op {
        FsUnitOp::CreateDir => std::fs::create_dir(p),
        FsUnitOp::CreateDirAll => std::fs::create_dir_all(p),
        FsUnitOp::RemoveFile => std::fs::remove_file(p),
        FsUnitOp::RemoveDir => std::fs::remove_dir(p),
        FsUnitOp::RemoveDirAll => std::fs::remove_dir_all(p),
    };
    match result {
        Ok(()) => Ok(Some(wrap_in_variant(state, "Result", 0, &[Value::unit()])?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_rename(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let from = extract_path_arg(state, args_start_reg, caller_base)?;
    let to = extract_path_arg(state, args_start_reg + 1, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &from) {
        return Ok(Some(denied));
    }
    if let Some(denied) = check_fs_permission(state, "write", &to) {
        return Ok(Some(denied));
    }
    match std::fs::rename(&from, &to) {
        Ok(()) => Ok(Some(wrap_in_variant(state, "Result", 0, &[Value::unit()])?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

fn intercept_copy(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let from = extract_path_arg(state, args_start_reg, caller_base)?;
    let to = extract_path_arg(state, args_start_reg + 1, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "read", &from) {
        return Ok(Some(denied));
    }
    if let Some(denied) = check_fs_permission(state, "write", &to) {
        return Ok(Some(denied));
    }
    match std::fs::copy(&from, &to) {
        Ok(n) => Ok(Some(wrap_in_variant(
            state,
            "Result",
            0,
            &[Value::from_i64(n as i64)],
        )?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

/// `core.io.fs.metadata(&Path) -> IoResult<Metadata>`.  Allocates the
/// canonical stdlib shape:
///
/// ```text
/// Metadata { raw: FsMetadataRaw }
/// FsMetadataRaw {
///     size: Int,
///     modified_secs: Int,
///     modified_nanos: Int,
///     accessed_secs: Int,
///     accessed_nanos: Int,
///     created_secs: Int,
///     created_nanos: Int,
///     mode: Int,
///     is_dir: Int,
///     is_file: Int,
///     is_symlink: Int,
/// }
/// ```
///
/// Field count: Metadata=1, FsMetadataRaw=11.  Stdlib's
/// `metadata.is_file()` / `is_dir()` / `is_symlink()` / `len()` / etc.
/// reads the raw fields directly.
fn intercept_metadata(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
    metadata: impl FnOnce(std::path::PathBuf) -> std::io::Result<std::fs::Metadata>,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    match metadata(std::path::PathBuf::from(path)) {
        Ok(m) => {
            let ft = m.file_type();
            let (msec, mnsec) = m
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| (d.as_secs() as i64, d.subsec_nanos() as i64))
                .unwrap_or((0, 0));
            let (asec, ansec) = m
                .accessed()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| (d.as_secs() as i64, d.subsec_nanos() as i64))
                .unwrap_or((0, 0));
            let (csec, cnsec) = m
                .created()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map(|d| (d.as_secs() as i64, d.subsec_nanos() as i64))
                .unwrap_or((0, 0));
            #[cfg(unix)]
            let mode = {
                use std::os::unix::fs::PermissionsExt;
                m.permissions().mode() as i64
            };
            #[cfg(not(unix))]
            let mode = if m.permissions().readonly() { 0o444 } else { 0o644 };
            let raw = alloc_record_n_fields(
                state,
                "core.io.fs.FsMetadataRaw",
                &[
                    Value::from_i64(m.len() as i64),
                    Value::from_i64(msec),
                    Value::from_i64(mnsec),
                    Value::from_i64(asec),
                    Value::from_i64(ansec),
                    Value::from_i64(csec),
                    Value::from_i64(cnsec),
                    Value::from_i64(mode),
                    Value::from_i64(if ft.is_dir() { 1 } else { 0 }),
                    Value::from_i64(if ft.is_file() { 1 } else { 0 }),
                    Value::from_i64(if ft.is_symlink() { 1 } else { 0 }),
                ],
            )?;
            let metadata = alloc_record_n_fields(state, "core.io.fs.Metadata", &[raw])?;
            Ok(Some(wrap_in_variant(state, "Result", 0, &[metadata])?))
        }
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

/// `core.io.fs.file_size(&Path) -> IoResult<Int>` — convenience wrapper.
fn intercept_file_size(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    match std::fs::metadata(&path) {
        Ok(m) => Ok(Some(wrap_in_variant(
            state,
            "Result",
            0,
            &[Value::from_i64(m.len() as i64)],
        )?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

/// `rm` (recursive=false) and `rm_rf` (recursive=true).  When the target
/// is a directory and `recursive` is true, removes the whole tree;
/// when false, falls through to file-level remove (which fails on dirs
/// per the OS — same semantics as the stdlib wrapper).
fn intercept_rm_smart(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
    recursive: bool,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &path) {
        return Ok(Some(denied));
    }
    let p = std::path::Path::new(&path);
    let result = if recursive {
        match std::fs::symlink_metadata(p) {
            Ok(m) if m.file_type().is_dir() => std::fs::remove_dir_all(p),
            Ok(_) => std::fs::remove_file(p),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    } else {
        std::fs::remove_file(p)
    };
    match result {
        Ok(()) => Ok(Some(wrap_in_variant(state, "Result", 0, &[Value::unit()])?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

/// `core.shell.builtins.which(name: &Text) -> Maybe<Path>` —
/// resolves a program name in `$PATH`.
fn intercept_which(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let name = extract_text_arg(state, args_start_reg, caller_base)?;
    match resolve_in_path(&name) {
        Some(p) => {
            let text = alloc_string_value(state, &p)?;
            let path = alloc_record_n_fields(state, "Path", &[text])?;
            Ok(Some(wrap_in_variant(state, "Maybe", 1, &[path])?))
        }
        None => Ok(Some(wrap_in_variant(state, "Maybe", 0, &[])?)),
    }
}

/// `core.shell.builtins.command_exists(name: &Text) -> Bool` —
/// `which(name).is_some()` short-circuit.
fn intercept_command_exists(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let name = extract_text_arg(state, args_start_reg, caller_base)?;
    Ok(Some(Value::from_bool(resolve_in_path(&name).is_some())))
}

/// Walk the user's `PATH` env var looking for an executable named `name`.
/// Returns the absolute path of the first match.  If `name` itself
/// contains a `/`, treats it as a literal path (no PATH lookup).
fn resolve_in_path(name: &str) -> Option<String> {
    if name.is_empty() {
        return None;
    }
    if name.contains('/') {
        let p = std::path::Path::new(name);
        if p.is_file() && is_executable(p) {
            return Some(name.to_string());
        }
        return None;
    }
    let path_env = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_env) {
        let candidate = dir.join(name);
        if candidate.is_file() && is_executable(&candidate) {
            return Some(candidate.to_string_lossy().to_string());
        }
    }
    None
}

#[cfg(unix)]
fn is_executable(p: &std::path::Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    std::fs::metadata(p)
        .map(|m| m.permissions().mode() & 0o111 != 0)
        .unwrap_or(false)
}

#[cfg(not(unix))]
fn is_executable(_p: &std::path::Path) -> bool {
    true
}

/// Two-arg `write(path, contents)` — choose between text and byte
/// payload by inspecting the second arg's heap shape. TEXT-typed
/// values flow through `extract_text_arg`; List-typed values flow
/// through `extract_byte_list_arg`. This unifies `core.io.file.write`
/// (text) and `core.io.fs.write` (bytes) under one bare-name match.
fn intercept_write_dispatch(
    state: &mut InterpreterState,
    args_start_reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let path = extract_path_arg(state, args_start_reg, caller_base)?;
    if let Some(denied) = check_fs_permission(state, "write", &path) {
        return Ok(Some(denied));
    }
    let contents_v = state
        .registers
        .get(caller_base, crate::instruction::Reg(args_start_reg + 1));
    // Same authority as the path argument — the CONTENTS of a write can
    // just as easily be `&record.field`, and a private one-hop peel
    // would silently write the debug rendering of a slot address.
    let unwrapped = super::cbgr_helpers::resolve_arg_value(state, contents_v)?;
    let result = if value_is_text(&unwrapped) {
        let text = extract_string(&unwrapped, state);
        std::fs::write(&path, text.as_bytes())
    } else {
        let bytes = extract_byte_list_arg(state, args_start_reg + 1, caller_base)?;
        std::fs::write(&path, &bytes)
    };
    match result {
        Ok(()) => Ok(Some(wrap_in_variant(state, "Result", 0, &[Value::unit()])?)),
        Err(e) => Ok(Some(build_io_err(state, &e)?)),
    }
}

/// Quick shape probe — does this Value carry text payload (the
/// canonical TEXT record or a small string)? Used to dispatch between
/// text-write and byte-write at `write(path, ...)`.
fn value_is_text(v: &Value) -> bool {
    if v.is_small_string() {
        return true;
    }
    if !v.is_ptr() || v.is_nil() {
        return false;
    }
    let ptr = v.as_ptr::<u8>();
    matches!(
        unsafe { heap::ObjectHeader::try_type_id(ptr) },
        Some(TypeId::TEXT)
    )
}

// ============================================================================
// Argument extraction
// ============================================================================

/// Extract a path argument, transparently unwrapping THREE shapes:
///
///  1. Bare `&Text` (`extract_text_arg` handles small + heap strings).
///  2. `&Path` — Verum's `Path is { inner: Text }` record. We peek
///  the first field of the heap record and try Text extraction on
///  it; on success the path is the inner Text.
///  3. CBGR-encoded references on top of either of the above.
///
/// Falls back to the empty string when the value is none of the
/// above — the caller's `std::fs::*` invocation will then surface a
/// `NotFound` error which the script can match on.
/// The path argument if the value IS one, `None` if it is not.
///
/// Split out of `extract_path_arg` for T1437: the intercept table keys on
/// (bare name, arity, module), and `write/2` in the file module is BOTH the
/// free `write(path, contents)` and `Write for File`'s
/// `write(&mut self, buf)`. Deciding whether to intercept therefore needs
/// to ask "is the first argument a path" WITHOUT committing to an answer —
/// and it must ask the same recogniser that the committed path uses, not a
/// copy of it, or the two drift.
fn try_extract_path_arg(
    state: &InterpreterState,
    reg: u16,
    caller_base: u32,
) -> InterpreterResult<Option<String>> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    // Unwrap CBGR-ref AND ThinRef.  Pre-fix only CBGR was unwrapped;
    // ThinRef-encoded `&path` arguments fell into the fast-text
    // branch as a non-Text value, hit the field-drill fallback with
    // garbage, and bottomed out in the `<value:bits>` debug
    // rendering — surfacing as `NotFound` against a path the user
    // never typed.
    // ONE authority for "what does this `&T` argument denote"
    // (`cbgr_helpers::resolve_arg_value`), whose own documentation says
    // every intercept consuming a `&T` MUST funnel through it. The
    // private copy that used to stand here peeled a register-ref and a
    // ThinRef but NOT a `cbgr_mutable_ptrs` interior pointer — the shape
    // `&record.field` produces (the `RefField` opcode). So a path held
    // in a struct field arrived as the raw address of the field SLOT,
    // failed every text probe, and bottomed out in the debug rendering
    // below: `write(&s.path, …)` created a file literally named
    // `<ptr@0x9d4831cf8>` in the working directory and returned `Ok(())`
    // (T0899). A store that keeps its own path in a field — which is
    // where any store keeps it — lost every byte and reported success.
    let unwrapped = super::cbgr_helpers::resolve_arg_value(state, v)?;
    Ok(path_from_resolved_value(state, unwrapped))
}

fn path_from_resolved_value(state: &InterpreterState, unwrapped: Value) -> Option<String> {
    // Fast path: it's already a Text.
    if value_is_text(&unwrapped) {
        return Some(extract_string(&unwrapped, state));
    }
    // Slow path: drill through the canonical 1- or 2-field record
    // shapes carrying a Text payload.
    //
    //   * `Path    { inner: Text }`        — 1 level: peek field 0
    //   * `PathBuf { path: Path { … } }`   — 2 levels: peek field 0
    //     of field 0
    //
    // Pre-fix this only drilled one level, so a `PathBuf` argument
    // (typical when user code calls `path_exists(&pathbuf.as_path())`
    // and as_path is intercepted by `path_ops_runtime`) returned the
    // inner Path-record pointer formatted as a debug string, and the
    // `std::path::Path::new(&path).exists()` host call then asked
    // about a path like `<ptr@0x600003a8c000>` which never exists.
    if unwrapped.is_ptr() && !unwrapped.is_nil() {
        let ptr = unwrapped.as_ptr::<u8>();
        if let Some(header) = unsafe { heap::ObjectHeader::try_from_ptr(ptr) }
            && (header.size as usize) >= std::mem::size_of::<Value>()
        {
            let field0 = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
            if value_is_text(&field0) {
                return Some(extract_string(&field0, state));
            }
            // Second level (PathBuf-shaped): if field0 is itself a
            // 1-field record whose own field 0 is a Text, return
            // that Text.
            if field0.is_ptr() && !field0.is_nil() {
                let inner_ptr = field0.as_ptr::<u8>();
                if let Some(inner_header) =
                    unsafe { heap::ObjectHeader::try_from_ptr(inner_ptr) }
                    && (inner_header.size as usize) >= std::mem::size_of::<Value>()
                {
                    let inner_field0 = unsafe {
                        *(inner_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value)
                    };
                    if value_is_text(&inner_field0) {
                        return Some(extract_string(&inner_field0, state));
                    }
                }
            }
        }
    }
    // Not a path in any shape this knows. It used to fall through to
    // `extract_string`'s `<value:…>` debug rendering, on the reasoning
    // that a visible wrong path beats a baffling NotFound. But a
    // rendering IS a valid filename: the host happily created
    // `<ptr@0x9d4831cf8>` in the working directory, so the failure that
    // was meant to be loud became a silent write to the wrong file
    // (T0899). A value that is not a path must not become one — answer
    // the empty string, which no `std::fs` call can satisfy, and say
    // on the log what arrived so the diagnosis the rendering was for
    // is still one `VERUM_LOG=warn` away.
    None
}

/// The path argument, or the empty string — which no `std::fs` call can
/// satisfy — plus a line on the log saying what arrived.
///
/// Callers that have already decided to intercept use this. Callers still
/// DECIDING use `try_extract_path_arg` and decline instead (T1437): a
/// method that merely shares a name with an intercepted free function must
/// run, not fail with an empty path.
fn extract_path_arg(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<String> {
    if let Some(p) = try_extract_path_arg(state, reg, caller_base)? {
        return Ok(p);
    }
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    let unwrapped = super::cbgr_helpers::resolve_arg_value(state, v)?;
    tracing::warn!(
        "file intercept: argument is not a path in any known shape \
         (received {}); refusing to treat its rendering as a filename",
        extract_string(&unwrapped, state),
    );
    Ok(String::new())
}

/// Extract a `&[Byte]` (or `List<Byte>`) argument from a register
/// into an owned `Vec<u8>`. Reads the List header `[len, cap,
/// backing_ptr]` and copies the byte payload.
pub(super) fn extract_byte_list_arg(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<Vec<u8>> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    extract_byte_list_from_value(state, v)
}

/// Value-form twin of [`extract_byte_list_arg`] for handlers that read
/// registers from the CURRENT frame (`state.get_reg`) rather than a
/// caller frame — the FfiExtended System sub-ops (ENV-IMPL-TRIO-1).
pub(super) fn extract_byte_list_from_value(state: &InterpreterState, v: Value) -> InterpreterResult<Vec<u8>> {
    // A `&[Byte]` argument reaches here through the same three
    // encodings a `&Text` does; one authority peels all of them.
    let unwrapped = super::cbgr_helpers::resolve_arg_value(state, v)?;
    Ok(bytes_from_resolved_list(unwrapped))
}

fn bytes_from_resolved_list(unwrapped: Value) -> Vec<u8> {
    // A BYTE_SLICE (528) is the representation-tagged borrowed byte view
    // that `Text.as_bytes()` (TextExtended::AsBytes) and slice ops produce
    // — NOT a heap List<Byte>. `core/base/env.vr`'s `var()` passes
    // `key.as_bytes()` into the `get_env_impl` intrinsic through here, and
    // the LIST-only decode below returned empty for it, so the env key was
    // always "" -> `std::env::var("")` -> MISSING for every variable
    // (T0477; and likewise every other `.as_bytes()`-fed `*_impl` path).
    // Read the (ptr, len) byte range directly via the canonical classifier.
    if let Some((ptr, len)) = heap::value_as_byte_slice(&unwrapped) {
        if ptr.is_null() || len == 0 {
            return Vec::new();
        }
        return unsafe { std::slice::from_raw_parts(ptr, len as usize).to_vec() };
    }
    if !unwrapped.is_ptr() || unwrapped.is_nil() {
        return Vec::new();
    }
    let base = unwrapped.as_ptr::<u8>();
    if base.is_null() {
        return Vec::new();
    }
    unsafe {
        let header = match heap::ObjectHeader::try_from_ptr(base) {
            Some(h) => h,
            None => return Vec::new(),
        };
        if header.type_id != TypeId::LIST {
            return Vec::new();
        }
        let data_ptr = base.add(heap::OBJECT_HEADER_SIZE) as *const Value;
        let len = (*data_ptr).as_i64() as usize;
        let backing_val = *data_ptr.add(2);
        if !backing_val.is_ptr() || backing_val.is_nil() {
            return Vec::new();
        }
        let backing_ptr = backing_val.as_ptr::<u8>();
        if backing_ptr.is_null() {
            return Vec::new();
        }
        // Backing is one Value-slot per element (List<Byte> stores
        // each byte as a NaN-boxed integer); unpack by truncating
        // each slot to u8. Mirrors `alloc_byte_list`.
        let backing_data = backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value;
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            out.push((*backing_data.add(i)).as_i64() as u8);
        }
        out
    }
}

// ============================================================================
// Permission gate
// ============================================================================

/// Check that the script has FileSystem permission for the given
/// access kind (`"read"` or `"write"`) and target path.  Returns
/// `Some(denied_err)` when blocked — the caller substitutes the
/// value into `dst` and short-circuits.  Returns `None` when
/// allowed.
///
/// **VBC-PERM-1 — granular target_id**: passes a stable
/// `target_id_for(path)` hash so a script frontmatter
/// `permissions = ["fs:read=./data"]` grants only that path
/// (the policy registry pre-populates `(FileSystem,
/// target_id_for("./data")) → Allow`).  The router falls through
/// to its `WILDCARD_TARGET_ID` fallback when the script's policy
/// has any wildcard fs grant — preserving backward compatibility
/// for scripts that grant `"fs:read"` without a target.
fn check_fs_permission(state: &mut InterpreterState, kind: &str, target_path: &str) -> Option<Value> {
    let scope = if kind == "write" {
        PermissionScope::FsWrite
    } else {
        PermissionScope::FsRead
    };
    if state.check_permission_target(scope, target_path) == PermissionDecision::Allow {
        return None;
    }
    // Build an Err(PermissionDenied) result with explicit read-vs-write detail.
    let kind_variant = build_io_error_kind(state, "PermissionDenied", 1).ok()?;
    let label = if kind == "write" {
        "fs:write"
    } else {
        "fs:read"
    };
    let msg = format!(
        "permission denied: filesystem {} to `{}` requires `{}` grant",
        kind, target_path, label
    );
    let msg_text = alloc_string_value(state, &msg).ok()?;
    let msg_some = wrap_in_variant(state, "Maybe", 1, &[msg_text]).ok()?;
    let stream_err =
        alloc_record_n_fields(state, "core.io.protocols.StreamError", &[kind_variant, msg_some]).ok()?;
    wrap_in_variant(state, "Result", 1, &[stream_err]).ok()
}

// ============================================================================
// Result/StreamError construction
// ============================================================================

fn build_io_err(state: &mut InterpreterState, e: &std::io::Error) -> InterpreterResult<Value> {
    use std::io::ErrorKind as K;
    let (kind_name, kind_tag) = match e.kind() {
        K::NotFound => ("NotFound", 0u32),
        K::PermissionDenied => ("PermissionDenied", 1),
        K::ConnectionRefused => ("ConnectionRefused", 2),
        K::ConnectionReset => ("ConnectionReset", 3),
        K::ConnectionAborted => ("ConnectionAborted", 4),
        K::NotConnected => ("NotConnected", 5),
        K::AddrInUse => ("AddrInUse", 6),
        K::AddrNotAvailable => ("AddrNotAvailable", 7),
        K::BrokenPipe => ("BrokenPipe", 8),
        K::AlreadyExists => ("AlreadyExists", 9),
        K::WouldBlock => ("WouldBlock", 10),
        K::InvalidInput => ("InvalidInput", 11),
        K::InvalidData => ("InvalidData", 12),
        K::TimedOut => ("TimedOut", 13),
        K::WriteZero => ("WriteZero", 14),
        K::Interrupted => ("Interrupted", 15),
        K::UnexpectedEof => ("UnexpectedEof", 16),
        K::OutOfMemory => ("OutOfMemory", 17),
        K::Unsupported => ("Unsupported", 18),
        _ => ("Other", 19),
    };
    let kind_variant = build_io_error_kind(state, kind_name, kind_tag)?;
    let msg_text = alloc_string_value(state, &format!("{}", e))?;
    let msg_some = wrap_in_variant(state, "Maybe", 1, &[msg_text])?;
    let stream_err = alloc_record_n_fields(state, "core.io.protocols.StreamError", &[kind_variant, msg_some])?;
    wrap_in_variant(state, "Result", 1, &[stream_err])
}

fn build_io_error_kind(
    state: &mut InterpreterState,
    _name: &str,
    tag: u32,
) -> InterpreterResult<Value> {
    // IoErrorKind is a unit-only sum type — variant has no payload.
    wrap_in_variant(state, "core.io.protocols.IoErrorKind", tag, &[])
}

// Heap helpers (`alloc_byte_list`, `alloc_record_n_fields`,
// `wrap_in_variant`, `lookup_type_id_by_name`) live in
// `super::heap_helpers` — single canonical source for all six
// Tier-0 intercept modules. See VBC-HEAP-1.
