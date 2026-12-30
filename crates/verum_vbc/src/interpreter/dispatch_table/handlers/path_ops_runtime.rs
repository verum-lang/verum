//! High-level Rust intercepts for `core.io.path.{Path, PathBuf}`
//! inherent methods.
//!
//! Sibling to `file_runtime.rs` (which intercepts `core.io.fs.*`
//! free functions). These method-shaped intercepts close the gap
//! left by stub-only registration: when the typechecker sees
//! `pathbuf.as_path()` and codegen emits a `CallM { method_id:
//! "as_path" }`, no real body is loaded into the user module —
//! `emit_missing_stub_descriptors` registers a `RetV` placeholder
//! so dispatch doesn't fail with "method not found", but the
//! placeholder returns Unit and downstream code that treats the
//! result as a `Path` crashes with "field write out of bounds".
//!
//! Each method here re-implements the stdlib body in Rust against
//! the runtime heap layout:
//!   * `Path  { inner: Text }`  — 1-field record, payload 8 bytes
//!   * `PathBuf { path: Path }` — 1-field record, payload 8 bytes
//!
//! # Methods intercepted
//!  * `PathBuf.as_path(&self) -> Path`         — returns the inner `path` field
//!  * `Path.to_path_buf(&self) -> PathBuf`     — wraps the receiver
//!  * `Path.join(&self, &Path) -> PathBuf`     — joins with `/`
//!  * `Path.join_str(&self, &Text) -> PathBuf` — joins with `/`
//!  * `PathBuf.join(&self, &Path) -> PathBuf`  — promoted via as_path
//!  * `PathBuf.join_str(&self, &Text) -> PathBuf`
//!  * `Path.as_str(&self) -> Text`             — returns the inner Text
//!  * `Path.to_str(&self) -> Text`             — alias of as_str
//!  * `PathBuf.as_str(&self) -> Text`          — drills through path.inner
//!  * `PathBuf.to_str(&self) -> Text`
//!  * `Path.parent(&self) -> Maybe<Path>`      — drops trailing component
//!  * `PathBuf.parent(&self) -> Maybe<Path>`

use super::super::super::error::InterpreterResult;
use super::heap_helpers::{alloc_record_n_fields, wrap_in_variant};
use super::string_helpers::{alloc_string_value, extract_string, is_heap_string};
use crate::interpreter::heap;
use crate::interpreter::state::InterpreterState;
use crate::value::Value;
use verum_common::Maybe;

enum PathMethod {
    AsPath,
    ToPathBuf,
    AsStr,
    Join,
    JoinStr,
    Parent,
}

fn resolve_method(name: &str) -> Maybe<PathMethod> {
    Some(match name {
        "as_path" => PathMethod::AsPath,
        "to_path_buf" | "to_path" => PathMethod::ToPathBuf,
        "as_str" | "to_str" => PathMethod::AsStr,
        "join" => PathMethod::Join,
        "join_str" => PathMethod::JoinStr,
        "parent" => PathMethod::Parent,
        _ => return None,
    })
}

fn resolve_inherent(func_name: &str, arg_count: u8) -> Maybe<PathMethod> {
    if arg_count == 0 {
        return None;
    }
    let (prefix, name) = func_name.rsplit_once('.')?;
    if !matches!(prefix.rsplit('.').next()?, "Path" | "PathBuf") {
        return None;
    }
    // Direct dispatch resolves the receiver before checking the remaining
    // argument count. Even a malformed join can fail during that resolution.
    resolve_method(name)
}

enum PathConstructor {
    Path,
    EmptyBuf,
    BufFromText,
    Join,
}

fn resolve_constructor(func_name: &str, arg_count: u8) -> Maybe<PathConstructor> {
    // The free helper accepts any qualification, including the bare name.
    if arg_count == 2 && func_name.rsplit('.').next() == Some("join") {
        return Some(PathConstructor::Join);
    }
    let mut parts = func_name.rsplit_terminator('.');
    let method = parts.next()?;
    let owner = parts.next()?;
    match (owner, method, arg_count) {
        ("Path", "new" | "from_str" | "from", 1) => Some(PathConstructor::Path),
        ("PathBuf", "new", 0) | ("PathBuf", "with_capacity", 1) => Some(PathConstructor::EmptyBuf),
        ("PathBuf", "from" | "from_str", 1) => Some(PathConstructor::BufFromText),
        _ => None,
    }
}

pub(super) fn accepts_call(func_name: &str, arg_count: u8) -> bool {
    resolve_constructor(func_name, arg_count).is_some()
        || resolve_inherent(func_name, arg_count).is_some()
}

/// Try to intercept a Path/PathBuf method call. Returns `Some(value)`
/// when the interception fires, `None` otherwise (caller falls through
/// to normal bytecode dispatch).
pub(in super::super) fn try_intercept_path_method(
    state: &mut InterpreterState,
    bare_method_name: &str,
    receiver: Value,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let Some(method) = resolve_method(bare_method_name) else {
        return Ok(None);
    };
    execute_method(
        state,
        method,
        receiver,
        args_start_reg,
        arg_count,
        caller_base,
    )
}

fn execute_method(
    state: &mut InterpreterState,
    method: PathMethod,
    receiver: Value,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    if !receiver.is_ptr() || receiver.is_nil() {
        return Ok(None);
    }
    // The receiver must look like a 1-field record (Path or PathBuf).
    // Recognise both shapes by reading field 0:
    //   * Text → receiver is a Path (`{ inner: Text }`)
    //   * Object that itself contains Text in field 0 → receiver is a PathBuf
    //     (`{ path: Path { inner: Text } }`)
    let inner_text_value = extract_path_inner_text(state, &receiver);
    let inner_text = match inner_text_value {
        Some(t) => t,
        None => return Ok(None),
    };
    match method {
        PathMethod::AsPath => {
            // The public method returns an owned Path. Its caller and the
            // source buffer may each retire as soon as their own scope ends.
            let new_text = alloc_string_value(state, &inner_text)?;
            let path = alloc_record_n_fields(state, "core.io.path.Path", &[new_text])?;
            Ok(Some(path))
        }
        PathMethod::ToPathBuf => {
            // Path.to_path_buf → PathBuf { path: Path { inner: Text } }
            let new_text = alloc_string_value(state, &inner_text)?;
            let new_path = alloc_record_n_fields(state, "core.io.path.Path", &[new_text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[new_path])?;
            Ok(Some(pathbuf))
        }
        PathMethod::AsStr => {
            let v = alloc_string_value(state, &inner_text)?;
            Ok(Some(v))
        }
        PathMethod::Join => {
            if arg_count != 1 {
                return Ok(None);
            }
            let other_raw = state
                .registers
                .get(caller_base, crate::instruction::Reg(args_start_reg));
            let other_val = super::heap_helpers::unwrap_ref(state, other_raw)?;
            let other_text = match extract_path_inner_text(state, &other_val) {
                Some(t) => t,
                None => match extract_string_if_text(state, &other_val) {
                    Some(t) => t,
                    None => return Ok(None),
                },
            };
            let joined = join_paths(&inner_text, &other_text);
            let new_text = alloc_string_value(state, &joined)?;
            let new_path = alloc_record_n_fields(state, "core.io.path.Path", &[new_text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[new_path])?;
            Ok(Some(pathbuf))
        }
        PathMethod::JoinStr => {
            if arg_count != 1 {
                return Ok(None);
            }
            let other_raw = state
                .registers
                .get(caller_base, crate::instruction::Reg(args_start_reg));
            let other_val = super::heap_helpers::unwrap_ref(state, other_raw)?;
            let other_text = match extract_string_if_text(state, &other_val) {
                Some(t) => t,
                None => return Ok(None),
            };
            let joined = join_paths(&inner_text, &other_text);
            let new_text = alloc_string_value(state, &joined)?;
            let new_path = alloc_record_n_fields(state, "core.io.path.Path", &[new_text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[new_path])?;
            Ok(Some(pathbuf))
        }
        PathMethod::Parent => {
            // Maybe<Path>: Some(parent) or None.
            // Strip trailing slash, then drop everything after the
            // last `/`.  No `/` → None.  `/` only → None.
            let trimmed = inner_text.trim_end_matches('/');
            let parent = match trimmed.rfind('/') {
                Some(0) => Some("/".to_string()),
                Some(i) => Some(trimmed[..i].to_string()),
                None => None,
            };
            match parent {
                Some(p) => {
                    let t = alloc_string_value(state, &p)?;
                    let path = alloc_record_n_fields(state, "core.io.path.Path", &[t])?;
                    // Maybe.Some has tag=1 (None=0, Some=1 by stdlib convention).
                    let some = wrap_in_variant(state, "Maybe", 1, &[path])?;
                    Ok(Some(some))
                }
                None => {
                    let none = wrap_in_variant(state, "Maybe", 0, &[])?;
                    Ok(Some(none))
                }
            }
        }
    }
}



fn read_field0(receiver: &Value) -> Option<Value> {
    if !receiver.is_ptr() || receiver.is_nil() {
        return None;
    }
    let ptr = receiver.as_ptr::<u8>();
    if ptr.is_null() {
        return None;
    }
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    if (header.size as usize) < std::mem::size_of::<Value>() {
        return None;
    }
    let v = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
    Some(v)
}

/// Extract an owned `String` from a `Value` that holds Verum `Text`
/// (small-string-inline or heap-backed), or `None` if it isn't text.
///
/// Shared with `script_runtime` (the `core.script` engine reads a script's
/// source `Text` argument through this) — kept in one place rather than
/// re-implemented per handler.
pub(super) fn extract_string_if_text(state: &InterpreterState, v: &Value) -> Option<String> {
    if v.is_small_string() {
        return Some(extract_string(v, state));
    }
    if is_heap_string(v) {
        return Some(extract_string(v, state));
    }
    None
}

/// Try to extract the inner Text content from a Path or PathBuf
/// receiver by drilling field 0 once or twice.
fn extract_path_inner_text(state: &InterpreterState, receiver: &Value) -> Option<String> {
    if let Some(t) = extract_string_if_text(state, receiver) {
        return Some(t);
    }
    let f0 = read_field0(receiver)?;
    if let Some(t) = extract_string_if_text(state, &f0) {
        return Some(t); // Path (field 0 is Text)
    }
    let f00 = read_field0(&f0)?;
    extract_string_if_text(state, &f00) // PathBuf (field 0 is Path, field 0 of Path is Text)
}

/// Concatenate two path components with a single `/` separator.
/// If `other` is absolute (starts with `/`), it replaces `base`.
fn join_paths(base: &str, other: &str) -> String {
    if other.starts_with('/') {
        return other.to_string();
    }
    if base.is_empty() {
        return other.to_string();
    }
    if base.ends_with('/') {
        format!("{}{}", base, other)
    } else {
        format!("{}/{}", base, other)
    }
}

/// Free-function intercept for Path / PathBuf constructors and free
/// helpers.  Sibling to `try_intercept_path_method` — same rationale
/// (stdlib bodies aren't loaded into the user module so RetV stubs
/// return Unit and downstream record-shape consumers crash).  Wired
/// from `calls.rs` next to `try_intercept_file_runtime` etc.
///
/// Functions intercepted (matched on the trailing simple name after
/// `rsplit('.').next()` so the qualified `core.io.path.Path.new` and
/// the bare `Path.new` both fire):
///
///  * `Path.new(s: &Text) -> Path`            — `{ inner: s.clone() }`
///  * `Path.from_str(s: &Text) -> Path`       — synonym for Path.new
///  * `PathBuf.new() -> PathBuf`              — `{ path: { inner: "" } }`
///  * `PathBuf.from(s: &Text) -> PathBuf`     — `{ path: { inner: s.clone() } }`
///  * `PathBuf.from_str(s: &Text) -> PathBuf` — synonym for PathBuf.from
///  * `PathBuf.with_capacity(_) -> PathBuf`   — capacity is a hint;
///    return an empty PathBuf (stdlib semantics: no observable side-effect).
pub(in super::super) fn try_intercept_path_constructor(
    state: &mut InterpreterState,
    func_name: &str,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    match resolve_constructor(func_name, arg_count) {
        Some(PathConstructor::Path) => {
            let s = match read_text_arg(state, args_start_reg, caller_base)? {
                Some(s) => s,
                None => return Ok(None),
            };
            let text = alloc_string_value(state, &s)?;
            let path = alloc_record_n_fields(state, "core.io.path.Path", &[text])?;
            Ok(Some(path))
        }
        Some(PathConstructor::EmptyBuf) => {
            let text = alloc_string_value(state, "")?;
            let path = alloc_record_n_fields(state, "core.io.path.Path", &[text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[path])?;
            Ok(Some(pathbuf))
        }
        Some(PathConstructor::BufFromText) => {
            let s = match read_text_arg(state, args_start_reg, caller_base)? {
                Some(s) => s,
                None => return Ok(None),
            };
            let text = alloc_string_value(state, &s)?;
            let path = alloc_record_n_fields(state, "core.io.path.Path", &[text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[path])?;
            Ok(Some(pathbuf))
        }
        Some(PathConstructor::Join) => {
            let base = read_path_arg(state, args_start_reg, caller_base)?;
            let other = read_path_arg(state, args_start_reg + 1, caller_base)?;
            let (Some(b), Some(o)) = (base, other) else {
                return Ok(None);
            };
            let joined = join_paths(&b, &o);
            let text = alloc_string_value(state, &joined)?;
            let path = alloc_record_n_fields(state, "core.io.path.Path", &[text])?;
            let pathbuf = alloc_record_n_fields(state, "core.io.path.PathBuf", &[path])?;
            Ok(Some(pathbuf))
        }
        None => Ok(None),
    }
}

/// Intercept `Call { func_id }` for inherent-method names of the
/// form `Path.<method>` / `PathBuf.<method>` (mostly emitted when
/// codegen statically resolved the method-call to a concrete
/// FunctionId because the receiver type was known at compile time
/// — bypassing the `CallM` path that `try_intercept_path_method`
/// covers).  Without this sibling, `p.join_str(&other)` where `p`
/// has static type `&Path` lands at the stub `RetV` body and
/// returns Unit; downstream `joined.as_path()` then operates on
/// Unit and crashes the file-runtime intercept ("path='<value:N>'
/// exists=false").
///
/// Treats `args[0]` as the receiver (mirroring the standard
/// `(self, …)` convention for inherent methods) and forwards to
/// the same per-method bodies as `try_intercept_path_method`.
pub(in super::super) fn try_intercept_path_inherent_call(
    state: &mut InterpreterState,
    func_name: &str,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let Some(method) = resolve_inherent(func_name, arg_count) else {
        return Ok(None);
    };
    // Receiver lives at args_start_reg; rebase the inner intercept
    // to args_start_reg+1 with arg_count-1 so it sees the same shape
    // as the CallM pathway.
    let recv_raw = state
        .registers
        .get(caller_base, crate::instruction::Reg(args_start_reg));
    let receiver = super::heap_helpers::unwrap_ref(state, recv_raw)?;
    execute_method(
        state,
        method,
        receiver,
        args_start_reg + 1,
        arg_count - 1,
        caller_base,
    )
}

fn read_text_arg(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<Option<String>> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    let v = super::heap_helpers::unwrap_ref(state, v)?;
    Ok(extract_string_if_text(state, &v))
}

fn read_path_arg(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<Option<String>> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    let v = super::heap_helpers::unwrap_ref(state, v)?;
    if let Some(s) = extract_string_if_text(state, &v) {
        return Ok(Some(s));
    }
    Ok(extract_path_inner_text(state, &v))
}
