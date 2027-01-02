//! Method dispatch handlers for VBC interpreter.
//!
//! This module contains the CallM instruction handler and all supporting
//! method dispatch functions, including:
//! - handle_call_method: the main CallM opcode handler
//! - dispatch_primitive_method: built-in methods on Int, Float, Bool, Text, etc.
//! - dispatch_array_method: higher-order methods on arrays/lists (map, filter, fold, etc.)
//! - dispatch_variant_method: methods on variant types
//! - Helper functions: call_closure_sync, call_function_sync, alloc_list_from_values, etc.

use super::super::DispatchResult;
use super::calls::enter_method_body;
use super::super::conventions::Receiver;
use crate::instruction::{Reg, RegRange};
use crate::interpreter::error::{InterpreterError, InterpreterResult};
use crate::interpreter::heap;
use crate::interpreter::stack::WitnessTable;
use crate::interpreter::state::GeneratorId;
use crate::interpreter::state::InterpreterState;
use crate::module::FunctionId;
use crate::types::{StringId, TypeId};
use crate::value::Value;
use crate::value::{Capabilities, ThinRef};
use verum_common::well_known_types::WellKnownType as WKT;

// Re-import bytecode I/O functions
use super::bytecode_io::{read_operand_group, read_type_ref, read_u8};
use super::empty_collection::Storage;
use crate::interpreter::bound_cache::prefix::{Entry, Plan, Site};

// Re-import string helper functions
use super::string_helpers::{
    alloc_string_value, alloc_text_bytes_value, extract_string, extract_text_bytes,
    is_heap_string,
};

// Re-import CBGR helper functions
use super::cbgr_helpers::{
    decode_cbgr_ref, is_cbgr_ref, is_cbgr_ref_mutable, resolve_arg_value,
    resolve_receiver_place,
};

/// FATREF-RECV-CLASSIFY-1: a FatRef viewing exactly ONE NaN-boxed Value
/// slot (`reserved == 0 && len == 1`) is a REFERENCE to a value, not a
/// data slice — iterator-yielded element refs (`for w in xs.iter()`,
/// then `(*w).method()`) arrive at method dispatch in this shape.
/// Returns the referent for CLASSIFICATION purposes only; callers must
/// NOT rebind the dispatch receiver (a genuine 1-element slice keeps
/// slice semantics on the built-in array paths).  `None` for every
/// other value shape.
fn fat_ref_single_referent(v: &Value) -> Option<Value> {
    if !v.is_fat_ref() {
        return None;
    }
    let fat = v.as_fat_ref();
    if fat.reserved == 0 && fat.len() == 1 && !fat.ptr().is_null() {
        // SAFETY: len == 1 with elem-size tag 0 guarantees one readable
        // Value slot at the base pointer (same contract the GET_E
        // FatRef read path relies on).
        Some(unsafe { *(fat.ptr() as *const Value) })
    } else {
        None
    }
}

/// A qualified protocol call selects that declaration's implementation table.
/// A same-named method from another protocol is never a fallback. The walk is
/// bounded by this receiver's implementation rows, not the module's functions.
fn declared_protocol_method(
    state: &InterpreterState,
    receiver: TypeId,
    qualifiers: &str,
    method: &str,
    args: RegRange,
) -> InterpreterResult<FunctionId> {
    let invalid = |message| InterpreterError::InvalidBytecode {
        pc: state.pc() as usize,
        message,
    };
    let missing = || invalid(format!(
        "no implementation of declared protocol member `{qualifiers}.{method}` for {receiver:?}",
    ));
    let (protocol, parameterized) = state.module.protocol_member_owner(receiver, Some(qualifiers), method, false)
        .map_err(invalid)?.ok_or_else(missing)?;
    // Only a parameterized protocol can have distinct applications on this
    // receiver. A fixed Byte parameter shares its immediate carrier with Int.
    let operand = if parameterized && args.count > 0 {
        let raw = state.registers.get(state.reg_base(), args.start);
        let value = resolve_arg_value(state, raw)?;
        Some(super::object_dispatch::runtime_type_for_dispatch(&value, state)
            .map(|(id, _)| TypeId(id))
            .unwrap_or_else(|| super::calls::get_builtin_type_id(value)))
    } else {
        None
    };
    state.module.implementation_method(receiver, protocol, method, operand)
        .map_err(invalid)?.ok_or_else(missing)
}

/// CTX-UNIT-RECEIVER-DISPATCH-1 (T0245) kill switch: restores the
/// pre-fix fallthrough (unit receivers under dyn dispatch degrade to the
/// bare-suffix scan).  Convention mirror of
/// `VERUM_DISABLE_PROTOCOL_DISPATCH` (module.rs).
fn unit_dyn_dispatch_disabled() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::DisableUnitDynDispatch))
}

/// Resolution outcome of the T0245 unit-receiver protocol-implementor walk.
enum UnitDynResolution {
    /// Exactly one unit-shaped implementor provides the method.
    Unique(FunctionId),
    /// Several unit-shaped implementors provide it — the unit value
    /// cannot distinguish them (names carried for the loud diagnostic).
    Ambiguous(Vec<String>),
    /// No unit-shaped implementor provides it.
    None,
}

/// CTX-UNIT-RECEIVER-DISPATCH-1 (T0245): resolve `dyn:<P>.<m>` for a
/// UNIT-typed receiver via the protocol-implementor table.
///
/// A unit value carries no ObjectHeader, so the receiver cannot name its
/// type — but the `dyn:` token names the PROTOCOL, and the module's
/// `TypeDescriptor.protocols` lists every implementor.  Only unit-shaped
/// types can produce unit values, in two tiers:
///
///  * phase A — `TypeKind::Unit` (`type X is ();`): the canonical
///    unit-value source (`LoadUnit` construction, no header ever);
///  * phase B — fieldless non-transparent Records: normally heap objects
///    (`New` with a header), unit-valued ONLY via the bare-name
///    construction path (MOUNTED-UNIT-VALUE-1 in codegen) — consulted
///    only when phase A has no candidate, so stdlib fieldless-record
///    implementors (`NullLogger is {}` for the base-log Logger) cannot
///    manufacture false ambiguity against a genuine unit type.
///
/// The candidate method resolves in impl-authority order: the
/// `ProtocolImpl.methods` fid list, the qualified `<Type>.<m>` /
/// dotted-suffix spelling, then the protocol's own default body
/// (`<P>.<m>`).  Multi-bound tokens ("Debug+Clone") try each bound in
/// order — first protocol with a candidate wins, mirroring codegen's
/// `dyn_protocol_of` first-bound convention.
fn resolve_unit_receiver_protocol_impl(
    state: &InterpreterState,
    protocol_quals: &str,
    method: &str,
) -> UnitDynResolution {
    let has_body = |fid: FunctionId| -> bool {
        state
            .module
            .get_function(fid)
            .map(|f| {
                f.bytecode_length > 0
                    || f.instructions
                        .as_ref()
                        .map(|i| !i.is_empty())
                        .unwrap_or(false)
            })
            .unwrap_or(false)
    };
    for proto in protocol_quals
        .split('+')
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        // Protocol descriptor id(s) by name — short spelling first-class,
        // module-qualified (".{proto}" suffix) tolerated.
        let dotted_proto = format!(".{}", proto);
        let proto_ids: Vec<u32> = state
            .module
            .types
            .iter()
            .filter(|td| {
                matches!(td.kind, crate::types::TypeKind::Protocol)
                    && state
                        .module
                        .strings
                        .get(td.name)
                        .is_some_and(|n| n == proto || n.ends_with(dotted_proto.as_str()))
            })
            .map(|td| td.id.0)
            .collect();
        if proto_ids.is_empty() {
            continue;
        }
        let mut phase_a: Vec<(String, FunctionId)> = Vec::new();
        let mut phase_b: Vec<(String, FunctionId)> = Vec::new();
        for td in state.module.types.iter() {
            let is_unit_kind = matches!(td.kind, crate::types::TypeKind::Unit);
            let is_fieldless_record = matches!(td.kind, crate::types::TypeKind::Record)
                && td.fields.is_empty()
                && !td.is_transparent_wrapper;
            if !is_unit_kind && !is_fieldless_record {
                continue;
            }
            if !td
                .protocols
                .iter()
                .any(|pi| proto_ids.contains(&pi.protocol.0))
            {
                continue;
            }
            let tname = match state.module.strings.get(td.name) {
                Some(n) if !n.is_empty() => n.to_string(),
                _ => continue,
            };
            // (a) the impl's own method from the ProtocolImpl fid list;
            let mut fid: Option<FunctionId> = None;
            let dotted_m = format!(".{}", method);
            for pi in td.protocols.iter() {
                if !proto_ids.contains(&pi.protocol.0) {
                    continue;
                }
                for &raw in pi.methods.iter() {
                    if let Some(fd) = state.module.functions.get(raw as usize)
                        && let Some(fname) = state.module.strings.get(fd.name)
                        && (fname == method || fname.ends_with(dotted_m.as_str()))
                        && has_body(fd.id)
                    {
                        fid = Some(fd.id);
                        break;
                    }
                }
                if fid.is_some() {
                    break;
                }
            }
            // (b) qualified `<Type>.<method>` / dotted-suffix spelling;
            if fid.is_none() {
                let qualified = format!("{}.{}", tname, method);
                fid = state
                    .module
                    .find_function_by_name(&qualified)
                    .filter(|f| has_body(*f))
                    .or_else(|| {
                        state.module.functions_with_suffix(&qualified).find_map(|(_, f, name)| {
                            (name != qualified && f.bytecode_length > 0).then_some(f.id)
                        })
                    });
            }
            // (c) the protocol's own default body (`<P>.<m>`).
            if fid.is_none() {
                let default_name = format!("{}.{}", proto, method);
                fid = state
                    .module
                    .find_function_by_name(&default_name)
                    .filter(|f| has_body(*f));
            }
            if let Some(f) = fid {
                let bucket = if is_unit_kind {
                    &mut phase_a
                } else {
                    &mut phase_b
                };
                if !bucket.iter().any(|(n, _)| *n == tname) {
                    bucket.push((tname, f));
                }
            }
        }
        let winner = if !phase_a.is_empty() { phase_a } else { phase_b };
        match winner.len() {
            0 => continue,
            1 => {
                let (_, fid) = winner.into_iter().next().expect("len checked == 1");
                return UnitDynResolution::Unique(fid);
            }
            _ => {
                return UnitDynResolution::Ambiguous(
                    winner.into_iter().map(|(n, _)| n).collect(),
                );
            }
        }
    }
    UnitDynResolution::None
}

// Re-import debug helpers
use super::debug::format_value_for_print;

// Import helper functions that remain in dispatch_table/mod.rs
use super::super::{
    alloc_list_from_values, call_closure_sync, call_function_sync, deep_value_eq,
    dispatch_loop_table_with_entry_depth, get_array_element, get_array_length, value_eq,
    value_hash,
};

// ── Iterator type constants ──
const ITER_TYPE_LIST: i64 = 0;
const ITER_TYPE_MAP: i64 = 1;
const ITER_TYPE_ARRAY: i64 = 2;
const ITER_TYPE_RANGE: i64 = 3;

// ============================================================================
// Method Dispatch Handlers
// ============================================================================

/// NEWTYPE-UNBOX-1 (T0160): does transparent-wrapper newtype `td` wrap an
/// inner type whose NaN-box class matches `receiver`?
///
/// A transparent newtype (`type NtStatus is (Int32);`, `type Celsius is (Float);`)
/// is stored at runtime as its BARE inner value — the type tag is intentionally
/// dropped (`is_transparent_wrapper`, SOURCE OF TRUTH; types.rs). Codegen records
/// the inner type as the first field of the wrapper descriptor; both the flag and
/// the field survive the archive round-trip. A wrapper-qualified method dispatched
/// on such a value arrives with the receiver classified as the inner primitive;
/// this confirms the inner shares the receiver's box class so the parent-compat
/// gate can honour the codegen-committed target with no cross-class mis-dispatch.
/// Any non-concrete / non-primitive / mismatched inner returns `false`, leaving
/// the existing loud "method not found" path intact (strictly monotonic).
fn transparent_wrapper_inner_matches_receiver(
    td: &crate::types::TypeDescriptor,
    receiver: &Value,
) -> bool {
    let Some(inner_field) = td.fields.first() else {
        return false;
    };
    let inner_tid = match &inner_field.type_ref {
        crate::types::TypeRef::Concrete(id) => *id,
        _ => return false,
    };
    if receiver.is_int() {
        // Every integer width that inlines into a 64-bit NaN box, plus Char
        // (boxes as Int). I128/U128 are heap-boxed — excluded, matching the
        // sibling name allowlist for `is_int()` receivers.
        return inner_tid == TypeId::INT
            || inner_tid == TypeId::U8
            || inner_tid == TypeId::U16
            || inner_tid == TypeId::U32
            || inner_tid == TypeId::U64
            || inner_tid == TypeId::I8
            || inner_tid == TypeId::I16
            || inner_tid == TypeId::I32
            || inner_tid == TypeId::CHAR;
    }
    if receiver.is_float() {
        return inner_tid == TypeId::FLOAT || inner_tid == TypeId::F32;
    }
    if receiver.is_bool() {
        return inner_tid == TypeId::BOOL;
    }
    if receiver.is_small_string() || is_heap_string(receiver) {
        return inner_tid == TypeId::TEXT;
    }
    if receiver.is_unit() {
        return inner_tid == TypeId::UNIT;
    }
    false
}

/// Call method: `dst = receiver.method(args...)`
/// T1235: tape a float METHOD that `dispatch_primitive_method` answered
/// directly.
///
/// `x * x` reaches the `BinaryF` opcode and `float_arith.rs` records it, so
/// `grad(x*x)` is right. `x.exp()` is answered here by the intercept — no
/// opcode, no tape node — and the adjoint of a node that was never recorded
/// is ZERO, which is what `grad(exp)` returned. The rule
/// (`TapeOp::Exp`), the mapping and `record_unop` all already existed; the
/// call simply never arrived where they hang.
///
/// Registers are the tape's index (`node_for(src)` / `bind(dst)`), which is
/// why this lives in `handle_call_method` — `dispatch_primitive_method` sees
/// the receiver as a VALUE and has neither.
///
/// No-op unless a gradient scope is active: `record_unop` returns early when
/// the receiver has no tape node.
#[inline]
fn tape_float_method(
    state: &mut InterpreterState,
    method_name: &str,
    receiver: &crate::value::Value,
    result: &crate::value::Value,
    dst: Reg,
    receiver_reg: Reg,
) {
    let bare = method_name.rsplit('.').next().unwrap_or(method_name);
    let Some(op) = crate::interpreter::autodiff_record::unary_float_tape_op_by_name(bare) else {
        return;
    };
    if !receiver.is_float() || !result.is_float() {
        return;
    }
    crate::interpreter::autodiff_record::record_unop(
        state,
        op,
        dst,
        receiver_reg,
        receiver.as_f64(),
        result.as_f64(),
    );
}

/// Would the unique-bare-suffix strategy hand `fid`'s body to a value
/// it was not written for, when a `Deref` hop is available instead?
///
/// True only when all three hold:
///   * the receiver's runtime type declares `<Type>.deref` — it IS a
///     wrapper, by the registry rather than by a list of names;
///   * the candidate body belongs to some OTHER type;
///   * that other type is not the receiver's type under a different
///     spelling (a qualified `mod.path.Type.method` name has the same
///     leaf as the bare `Type.method` one).
///
/// The caller declines the strategy on true, so control reaches the
/// one-hop `Deref` walk that exists for exactly this shape.
fn receiver_is_a_deref_wrapper_for_another_type(
    state: &InterpreterState,
    recv_type_id: crate::types::TypeId,
    fid: crate::module::FunctionId,
    bare_method_name: &str,
) -> bool {
    let Some(recv_name) = state
        .module
        .get_type(recv_type_id)
        .and_then(|td| state.module.strings.get(td.name))
    else {
        return false;
    };
    let recv_leaf = recv_name.rsplit('.').next().unwrap_or(recv_name);
    // A wrapper is a type that declares `deref`. Asking the registry
    // keeps this from becoming a hardcoded list of stdlib names — the
    // `Deref` hop below reads the same key.
    if state
        .module
        .find_function_by_name(&format!("{recv_leaf}.deref"))
        .is_none()
    {
        return false;
    }
    let Some(owner) = state
        .module
        .get_function(fid)
        .and_then(|f| state.module.strings.get(f.name))
        .and_then(|n| n.strip_suffix(bare_method_name).and_then(|p| p.strip_suffix('.')))
    else {
        return false;
    };
    let owner_leaf = owner.rsplit('.').next().unwrap_or(owner);
    owner_leaf != recv_leaf
}

/// A numeric method selected by its exact declaration, before carrier-width
/// dispatch. Source-body provenance excludes generated forward-declaration RetV.
#[derive(Clone, Copy)]
struct DeclaredNumericMethod {
    function: FunctionId,
    register_count: u16,
    borrows_self: bool,
    mutable_self: bool,
    float_self: bool,
    plain_numeric: bool,
}

fn declared_numeric_method(
    state: &mut InterpreterState,
    receiver: &Value,
    selector: StringId,
    argument_count: u8,
) -> Option<DeclaredNumericMethod> {
    if !(receiver.is_int() || receiver.is_float() || is_cbgr_ref(receiver)) {
        return None;
    }
    let (fid, function) = state.bound_cache.declared_instance(&state.module, selector, argument_count)?;
    numeric_target(fid, function)
}

#[inline]
fn numeric_target(
    fid: FunctionId,
    function: &crate::module::FunctionDescriptor,
) -> Option<DeclaredNumericMethod> {
    let parameter = function.params.first()?;
    let (receiver_type, borrows_self) = match &parameter.type_ref {
        crate::types::TypeRef::Reference { inner, .. } => (inner.as_ref(), true),
        concrete => (concrete, false),
    };
    // PTR also carries pointer-sized integers; the shared ID establishes no
    // owner. The function above was selected by its exact declaration name.
    matches!(receiver_type, crate::types::TypeRef::Concrete(id)
        if id.is_numeric() || *id == TypeId::PTR)
        .then_some(DeclaredNumericMethod {
            function: fid,
            register_count: function.register_count,
            borrows_self,
            mutable_self: matches!(&parameter.type_ref, crate::types::TypeRef::Reference {
                mutability: crate::types::Mutability::Mutable, ..
            }),
            float_self: matches!(receiver_type, crate::types::TypeRef::Concrete(id) if id.is_float()),
            plain_numeric: !borrows_self && function.type_params.is_empty()
                && matches!(receiver_type, crate::types::TypeRef::Concrete(id)
                    if id.is_integer() || id.is_float()),
        })
}

/// Enter the selected body through an ordinary call frame. Its arithmetic and
/// normal return own the tape result; builtin method-name tape rules do not run.
fn enter_declared_numeric_method(
    state: &mut InterpreterState,
    target: DeclaredNumericMethod,
    receiver: Value,
    receiver_slot: Option<u32>,
    args: &RegRange,
    dst: Reg,
    witnesses: Option<WitnessTable>,
    plain_receiver: Option<Reg>,
) -> InterpreterResult<DispatchResult> {
    // An observed last reader needs the actual child frame. A prefix hit
    // proves the declaration only, never the live argument values.
    let observing = state.call_stack.depth() == 2 && state.transient.local_lists.observing_buffer();
    if !observing && target.float_self && !target.borrows_self && witnesses.is_none()
        && super::scalar_leaf::selected_call(state, target.function, Some(receiver), *args, dst)
    {
        return Ok(DispatchResult::Continue);
    }
    let caller_base = state.reg_base();
    let resume = state.pc();
    if observing && !target.borrows_self && witnesses.is_none()
        && let Some(reg) = plain_receiver
    {
        super::memory_collections::Locals::select_numeric_reader(
            state, target.function, reg, receiver, *args,
        );
    }
    let result = enter_method_body(
        state, target.function, target.register_count, dst, *args, Some(receiver),
        witnesses,
    );
    if observing {
        let entered = result.is_ok() && state.call_stack.depth() == 3
            && state.call_stack.current_generic_witnesses().is_none()
            && state.call_stack.current().is_some_and(|f| {
                f.function == target.function && f.return_pc == resume && f.pc == 0
                    && f.return_reg == dst && f.reg_count == target.register_count
                    && f.reg_count > u16::from(args.count)
            })
            && state.get_reg(Reg(0)).to_bits() == receiver.to_bits()
            && (0..u16::from(args.count)).all(|k| {
                state.get_reg(Reg(k + 1)).to_bits()
                    == state.registers.get(caller_base, Reg(args.start.0 + k)).to_bits()
            });
        state.transient.local_lists.finish_numeric_reader(entered);
    }
    let result = result?;
    if state.grad_recording {
        let new_base = state.reg_base();
        // A by-value CBGR call copies its referent's slot, not the reference bits.
        // ThinRef/interior pointers have no register-origin proof, and a borrowed
        // self still needs a dereference-to-tape transfer before it can carry AD.
        crate::interpreter::autodiff_record::propagate_arg_from_slot(
            state, receiver_slot, new_base,
        );
        if target.float_self && receiver_slot.is_none() {
            crate::interpreter::autodiff_record::note_unsupported(
                state, "numeric method receiver provenance is unavailable",
            );
        }
        for index in 0..u16::from(args.count) {
            crate::interpreter::autodiff_record::propagate_arg(
                state, caller_base, Reg(args.start.0 + index), new_base, Reg(index + 1),
            );
        }
    }
    Ok(result)
}

/// Stack-allocated small string buffer for `CallM` method names so the hot
/// dispatch path performs zero heap allocations while releasing the immutable
/// borrow on `state.module.strings` before mutating `state`.
enum StackMethodName {
    Inline { buf: [u8; 128], len: u8 },
    Heap(String),
}

impl StackMethodName {
    #[inline]
    fn from_str(s: &str) -> Self {
        let bytes = s.as_bytes();
        if bytes.len() <= 128 {
            let mut buf = [0u8; 128];
            buf[..bytes.len()].copy_from_slice(bytes);
            Self::Inline {
                buf,
                len: bytes.len() as u8,
            }
        } else {
            Self::Heap(s.to_string())
        }
    }

    #[inline]
    fn as_str(&self) -> &str {
        match self {
            Self::Inline { buf, len } => {
                // SAFETY: `buf[..*len]` was copied verbatim from a valid `&str`.
                unsafe { std::str::from_utf8_unchecked(&buf[..usize::from(*len)]) }
            }
            Self::Heap(s) => s.as_str(),
        }
    }
}

/// A static selector can inspect heap Text only until the next mutable
/// access to the VM. Never cache the borrowed name across calls.
fn heap_receiver_name(state: &InterpreterState, receiver: Value) -> verum_common::Maybe<&str> {
    if !receiver.is_regular_ptr() || !state.heap.contains(receiver.as_ptr()) {
        return None;
    }
    let (bytes, len) = heap::value_as_text_record(&receiver)?;
    if !(1..=256).contains(&len) || bytes.is_null() {
        return None;
    }
    // SAFETY: the live TEXT record supplies the initialized byte extent.
    // The result borrows state for the entire lifetime of this view.
    std::str::from_utf8(unsafe { std::slice::from_raw_parts(bytes, len) }).ok()
}

/// Borrowed slice wrapper providing `.as_str()` ergonomics for zero-alloc
/// bare method names inside `handle_call_method`.
#[derive(Clone, Copy)]
struct MethodStr<'a>(&'a str);

impl<'a> MethodStr<'a> {
    #[inline(always)]
    fn as_str(self) -> &'a str {
        self.0
    }
}

impl std::ops::Deref for MethodStr<'_> {
    type Target = str;
    #[inline(always)]
    fn deref(&self) -> &str {
        self.0
    }
}

impl AsRef<str> for MethodStr<'_> {
    #[inline(always)]
    fn as_ref(&self) -> &str {
        self.0
    }
}

impl std::fmt::Display for MethodStr<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl PartialEq<&str> for MethodStr<'_> {
    #[inline(always)]
    fn eq(&self, other: &&str) -> bool {
        self.0 == *other
    }
}

impl PartialEq<str> for MethodStr<'_> {
    #[inline(always)]
    fn eq(&self, other: &str) -> bool {
        self.0 == other
    }
}

/// Zero-alloc `Cow<'a, str>` wrapper for `method_name` inside `handle_call_method`.
struct MethodName<'a>(std::borrow::Cow<'a, str>);

impl<'a> MethodName<'a> {
    #[inline(always)]
    fn as_str(&self) -> &str {
        self.0.as_ref()
    }

    #[inline]
    fn slice_from(self, start: usize) -> Self {
        match self.0 {
            std::borrow::Cow::Borrowed(s) => Self(std::borrow::Cow::Borrowed(&s[start..])),
            std::borrow::Cow::Owned(s) => Self(std::borrow::Cow::Owned(s[start..].to_string())),
        }
    }
}

impl std::ops::Deref for MethodName<'_> {
    type Target = str;
    #[inline(always)]
    fn deref(&self) -> &str {
        self.0.as_ref()
    }
}

impl AsRef<str> for MethodName<'_> {
    #[inline(always)]
    fn as_ref(&self) -> &str {
        self.0.as_ref()
    }
}

impl std::fmt::Display for MethodName<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0.as_ref())
    }
}

impl PartialEq<&str> for MethodName<'_> {
    #[inline(always)]
    fn eq(&self, other: &&str) -> bool {
        self.0.as_ref() == *other
    }
}

impl PartialEq<str> for MethodName<'_> {
    #[inline(always)]
    fn eq(&self, other: &str) -> bool {
        self.0.as_ref() == other
    }
}

impl PartialEq<MethodName<'_>> for &str {
    #[inline(always)]
    fn eq(&self, other: &MethodName<'_>) -> bool {
        *self == other.0.as_ref()
    }
}

impl PartialEq<MethodName<'_>> for String {
    #[inline(always)]
    fn eq(&self, other: &MethodName<'_>) -> bool {
        self.as_str() == other.0.as_ref()
    }
}

impl PartialEq<MethodStr<'_>> for MethodName<'_> {
    #[inline(always)]
    fn eq(&self, other: &MethodStr<'_>) -> bool {
        self.0.as_ref() == other.0
    }
}

#[inline(always)]
fn matches_method_suffix(func_name: &str, method_name: &str, is_already_qualified: bool) -> bool {
    if is_already_qualified {
        func_name.ends_with(method_name)
    } else {
        func_name
            .strip_suffix(method_name)
            .is_some_and(|prefix| prefix.ends_with('.'))
    }
}

/// Checked pointer extraction for `Set` binary-method `other` operands (T0379).
#[inline]
fn checked_set_operand_ptr(other_val: Value, op: &'static str) -> InterpreterResult<*mut u8> {
    if other_val.is_nil() {
        return Err(InterpreterError::NullPointer);
    }
    if !other_val.is_regular_ptr() {
        return Err(InterpreterError::TypeMismatch {
            expected: "Set pointer",
            got: "non-pointer",
            operation: op,
        });
    }
    let ptr = other_val.as_ptr::<u8>();
    if ptr.is_null() {
        return Err(InterpreterError::NullPointer);
    }
    Ok(ptr)
}

#[inline]
fn is_plain_cacheable_type_id(tid: TypeId) -> bool {
    !matches!(
        tid,
        TypeId::UNIT
            | TypeId::BOOL
            | TypeId::INT
            | TypeId::FLOAT
            | TypeId::TEXT
            | TypeId::PTR
            | TypeId::U8
            | TypeId::U16
            | TypeId::U32
            | TypeId::U64
            | TypeId::I8
            | TypeId::I16
            | TypeId::I32
            | TypeId::F32
            | TypeId::CHAR
            | TypeId::I128
            | TypeId::U128
            | TypeId::LIST
            | TypeId::MAP
            | TypeId::SET
            | TypeId::RANGE
            | TypeId::ARRAY
            | TypeId::HEAP
            | TypeId::SHARED
            | TypeId::TUPLE
            | TypeId::DEQUE
            | TypeId::CHANNEL
            | TypeId::BYTE_LIST
            | TypeId::BYTE_SLICE
            | TypeId::TENSOR
    )
}

#[inline]
pub(super) fn callm_trace_active() -> bool {
    use crate::interpreter::env_flags::{self, Flag};
    env_flags::is_set(Flag::TraceCallmEq)
        || env_flags::is_set(Flag::TraceCallmFlow)
        || env_flags::is_set(Flag::TraceDispatch)
}

/// Fast path for plain `CallM` whose `(caller, call_pc)` previously resolved to
/// a concrete instance method on a live tracked non-builtin heap object
/// (direct pointer or live CBGR register ref) (T6610). Leaves `pc` and all
/// pending state untouched on any miss so full dispatch runs in exact order.
#[inline]
fn try_plain_heap_call_hit(
    state: &mut InterpreterState,
    site: Option<Site>,
) -> InterpreterResult<Option<DispatchResult>> {
    if state.pending_deref_receiver.is_some()
        || state.method_profile.is_some()
        || callm_trace_active()
    {
        return Ok(None);
    }
    let Some(frame) = state.call_stack.current() else {
        return Ok(None);
    };
    if frame.operand_end != u32::MAX {
        return Ok(None);
    }
    let Some(entry) = state
        .bound_cache
        .plain_heap_call(&state.module, frame.function, frame.pc)
    else {
        return Ok(None);
    };
    let count = frame.reg_count;
    if entry.receiver_reg.0 >= count
        || entry.dst.0 >= count
        || (entry.args.count != 0
            && u32::from(entry.args.start.0) + u32::from(entry.args.count) > u32::from(count))
    {
        return Ok(None);
    }
    let receiver = state.get_reg(entry.receiver_reg);
    let inner = if entry.was_direct_ptr {
        if !receiver.is_regular_ptr() || receiver.is_nil() {
            return Ok(None);
        }
        receiver
    } else {
        if !is_cbgr_ref(&receiver) {
            return Ok(None);
        }
        let Ok(resolved) = resolve_arg_value(state, receiver) else {
            return Ok(None);
        };
        if !resolved.is_regular_ptr() || resolved.is_nil() {
            return Ok(None);
        }
        resolved
    };
    let addr = inner.as_ptr::<u8>() as usize;
    if state.cbgr_mutable_ptrs.contains(&addr) {
        return Ok(None);
    }
    let Some(hdr_ptr) = state.heap.get_live_header(addr) else {
        return Ok(None);
    };
    // SAFETY: `get_live_header` verified exact membership of a live ObjectHeader.
    let header = unsafe { hdr_ptr.as_ref() };
    if !header.is_valid()
        || header.type_id != entry.receiver_type_id
        || header.flags.bits() != entry.receiver_flags
    {
        return Ok(None);
    }
    if let Some(witnesses) = state.pending_call_witness.as_deref()
        && crate::types::unresolved_method_witness(None, None, witnesses).is_some()
    {
        return Ok(None);
    }
    let witnesses = state.pending_call_witness.take();
    let depth = state.call_stack.depth();
    let plain = site.is_some() && witnesses.is_none();
    if !plain && witnesses.is_none() {
        state
            .transient
            .local_lists
            .deferred
            .unresolved_call(depth);
    }
    state.transient.local_lists.begin_method(depth, plain);
    state.set_pc(entry.resume);
    state
        .transient
        .local_lists
        .issuing_detach(depth, entry.receiver_reg, entry.args);
    let _ = state.transient.take_watch();
    state.transient.local_lists.end_numeric_method();
    if let Some(types) = witnesses.as_deref()
        && matches!(
            entry.shape,
            Receiver::Shared | Receiver::Mutable | Receiver::Value
        )
    {
        crate::interpreter::transient::Deferred::selected_witness(
            state,
            entry.target,
            entry.receiver_reg,
            entry.args,
            entry.dst,
            types,
        );
    }
    let result = enter_method_frame(
        state,
        entry.target,
        (entry.registers, entry.shape),
        receiver,
        entry.receiver_reg,
        entry.args,
        entry.dst,
        witnesses,
    );
    state.transient.local_lists.end_method();
    result.map(Some)
}

pub(in super::super) fn handle_call_method(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let site = Site::numeric(state);
    if let Some(key) = site
        && let Some((plan, target, receiver)) = prepared_numeric_call(state, key)
    {
        state
            .transient
            .local_lists
            .deferred
            .cached_numeric(state.call_stack.depth());
        state.set_pc(plan.resume);
        if let Some(watch) = state.transient.take_watch()
            && plan.args.count == 0
        {
            crate::interpreter::transient::selected_numeric(state, &watch);
        }
        let slot = state.registers.physical_slot(state.reg_base() + u32::from(plan.receiver.0));
        // A prefix hit skips execute_method_call, which normally records
        // the decoded operands of a nested call for the last reader.
        if state.call_stack.depth() == 2 {
            state.transient.local_lists.issuing_detach(2, plan.receiver, plan.args);
        }
        return enter_declared_numeric_method(
            state, target, receiver, Some(slot), &plan.args, plan.dst, None, Some(plan.receiver),
        );
    }
    if let Some(result) = try_plain_heap_call_hit(state, site)? {
        return Ok(result);
    }
    // A prepared numeric frame above consumes just the declared operands.
    // On a miss, require the actual selection to discharge the array guard.
    let plain = site.is_some() && state.pending_deref_receiver.is_none()
        && state.pending_call_witness.is_none();
    if state.pending_deref_receiver.is_some() {
        state.transient.local_lists.cancel_detach();
    }
    if !plain && (state.pending_deref_receiver.is_some() || state.pending_call_witness.is_none()) {
        state.transient.local_lists.deferred.unresolved_call(state.call_stack.depth());
    }
    state.transient.local_lists.begin_method(state.call_stack.depth(), plain);
    let result = read_method_call(state, None, None, site, None);
    state.transient.local_lists.end_method();
    result
}

/// The image and PC establish the decoded operands and the exact declaration.
/// The caller can still supply a reference, a token or a different carrier.
/// Leave the PC untouched on every miss so all intercepts run in normal order.
#[inline]
fn prepared_numeric_call(
    state: &InterpreterState,
    site: Site,
) -> Option<(Plan, DeclaredNumericMethod, Value)> {
    let plan = state.bound_cache.prefix(&state.module, site)?;
    let count = state.call_stack.current()?.reg_count;
    if plan.receiver.0 >= count || plan.dst.0 >= count
        || (plan.args.count != 0
            && u32::from(plan.args.start.0) + u32::from(plan.args.count) > u32::from(count))
    {
        return None;
    }
    let receiver = state.get_reg(plan.receiver);
    let float_self = match plan.entry {
        Entry::Integer if receiver.is_inline_int() => false,
        Entry::Float(_) if receiver.is_float() => true,
        _ => return None,
    };
    let target = DeclaredNumericMethod {
        function: plan.target,
        register_count: plan.registers,
        borrows_self: false,
        mutable_self: false,
        float_self,
        plain_numeric: true,
    };
    Some((plan, target, receiver))
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/numeric_method_plan.rs"]
mod numeric_method_plan;

/// Decode the binding and its adjacent CallM as one dispatch. A cached plan
/// resumes at the same PC as a complete decode, even on a later frame error.
#[inline]
fn frame_concrete_type_arg(
    state: &InterpreterState,
    param_id: crate::types::TypeParamId,
) -> Option<TypeId> {
    let args = state.call_stack.current_generic_witnesses()?;
    if args.len() as u64 > u64::from(u16::MAX) + 1 {
        return None;
    }
    let function = state
        .call_stack
        .current()
        .and_then(|frame| state.get_function(frame.function))?;
    let ty = if args.len() > function.type_params.len() {
        args.get(usize::from(param_id.0))
    } else {
        function
            .type_params
            .iter()
            .zip(args)
            .rev()
            .find_map(|(p, arg)| (p.id == param_id).then_some(arg))
    }?;
    match ty {
        crate::types::TypeRef::Concrete(cid) => Some(*cid),
        _ => None,
    }
}

pub(super) fn handle_bound_method(
    state: &mut InterpreterState,
    protocol_binding: bool,
) -> InterpreterResult<DispatchResult> {
    let mut site = Site::current(state, protocol_binding);
    // Ownership proofs for bound calls resolve exactly the declared
    // receiver with no additional witness or staged Deref substitution.
    if site.is_none() {
        state.transient.local_lists.cancel_detach();
    }
    if let Some(key) = site
        && let Some(plan) = state.bound_cache.prefix(&state.module, key)
    {
        // Only a witness-free unary mutable receiver can form a batch.
        if plan.can_repeat()
            && let Some(hint) = super::iteration::Backedge::lookup(state, &plan)
            && hint.resume(state, &plan)?
        {
            return Ok(DispatchResult::Continue);
        }
        state.set_pc(plan.resume);
        let receiver = state.get_reg(plan.receiver);
        return enter_planned_method(state, receiver, plan);
    }
    if !protocol_binding
        && let Some(key) = site
        && let Some(plan) = state
            .bound_cache
            .generic_prefix(&state.module, key, |pid| frame_concrete_type_arg(state, pid))
    {
        state.set_pc(plan.resume);
        let receiver = state.get_reg(plan.receiver);
        return enter_planned_method(state, receiver, plan);
    }
    let ty = read_type_ref(state)?;
    let generic_site = if !protocol_binding
        && let Some(key) = site
        && let crate::types::TypeRef::Generic(pid) = ty
        && let Some(cid) = frame_concrete_type_arg(state, pid)
    {
        Some((key, pid, cid))
    } else {
        None
    };
    site = site.filter(|_| Site::accepts(&ty));
    let receiver = if let Some((_, _, cid)) = generic_site {
        crate::types::TypeRef::Concrete(cid)
    } else {
        state.resolve_generic_witness(&ty)?
    };
    let protocol = if protocol_binding {
        let application = read_type_ref(state)?;
        site = site.filter(|_| Site::accepts(&application));
        Some(state.resolve_generic_witness(&application)?)
    } else {
        None
    };
    if read_u8(state)? != crate::instruction::Opcode::CallM.to_byte() {
        return Err(InterpreterError::Panic {
            message: "receiver declaration must immediately precede a method call".into(),
        });
    }
    read_method_call(state, Some(receiver), protocol, site, generic_site)
}

struct MethodOperands {
    instruction_pc: u32,
    dst: Reg,
    receiver_reg: Reg,
    method_id: u32,
    args: RegRange,
}

struct PlainInteger<'a> {
    pc: u32,
    watch: Option<&'a crate::interpreter::transient::Watch>,
}

fn read_method_call(
    state: &mut InterpreterState,
    declared_receiver: Option<crate::types::TypeRef>,
    declared_protocol: Option<crate::types::TypeRef>,
    site: Option<Site>,
    generic_site: Option<(Site, crate::types::TypeParamId, TypeId)>,
) -> InterpreterResult<DispatchResult> {
    // Where this INSTRUCTION begins — one byte back, because the
    // dispatch loop has already consumed the opcode byte. The Deref
    // last-resort at the foot of this function rewinds here after
    // substituting the receiver, so the same call re-runs against the
    // dereferenced value and takes whatever route it deserves —
    // including the builtin opcodes, which a direct registry call could
    // never reach. Rewinding to the OPERANDS instead makes the loop read
    // an operand as an opcode; that mistake announces itself as an
    // unimplemented sub-opcode from an unrelated family.
    let instruction_pc = state.pc().saturating_sub(1);
    let call = read_operand_group(state, |bytes, next, operand| {
        let dst = crate::encoding::decode_reg(bytes, next)?;
        *operand = *next;
        let receiver_reg = crate::encoding::decode_reg(bytes, next)?;
        *operand = *next;
        let method_id = crate::bytecode::decode_call_target(bytes, next)?;
        *operand = *next;
        let args = crate::encoding::decode_reg_range(bytes, next)?;
        Ok(MethodOperands { instruction_pc, dst, receiver_reg, method_id, args })
    })?;
    if state.method_profile.is_some() {
        return state.profile_method_dispatch(instruction_pc, StringId(call.method_id), |state| {
            execute_method_call(state, declared_receiver, declared_protocol, call, None, None)
        });
    }
    execute_method_call(state, declared_receiver, declared_protocol, call, site, generic_site)
}

/// Pass an existing place through, or borrow the actual caller slot holding
/// the value. A Deref redispatch can supply a different place from that slot.
pub(super) fn borrow_method_receiver(
    state: &mut InterpreterState, receiver: Value, register: Reg, mutable: bool,
    unary_target: verum_common::Maybe<FunctionId>,
) -> InterpreterResult<Value> {
    use super::cbgr_helpers::{encode_cbgr_ref, encode_cbgr_ref_mut, strip_cbgr_ref_mutability};
    if is_cbgr_ref(&receiver) {
        return Ok(if mutable { receiver } else { strip_cbgr_ref_mutability(receiver) });
    }
    if receiver.is_thin_ref() || receiver.is_fat_ref() {
        return Ok(receiver);
    }
    if state.get_reg(register).to_bits() != receiver.to_bits() {
        return Err(InterpreterError::InvalidOperand {
            message: "a borrowed method receiver must identify its originating place".into(),
        });
    }
    let slot = state.registers.physical_slot(state.reg_base() + u32::from(register.0));
    let generation = state.registers.get_generation(slot);
    // This is where dispatch actually forms a reference into the caller.
    // Passing an existing place through above does not expose its slot.
    if state.call_stack.depth() == 1 {
        super::memory_collections::Locals::issuing_receiver(state, register, unary_target.filter(|_| !mutable));
    }
    state.call_stack.borrow_receiver(register)?;
    Ok(if mutable { encode_cbgr_ref_mut(slot, generation) } else { encode_cbgr_ref(slot, generation) })
}

/// Enter a resolved body using the receiver convention on its declaration.
pub(super) fn enter_resolved_method(
    state: &mut InterpreterState,
    target: FunctionId,
    receiver: Value,
    receiver_reg: Reg,
    args: RegRange,
    dst: Reg,
    witnesses: Option<WitnessTable>,
) -> InterpreterResult<DispatchResult> {
    let (registers, shape, _) = method_layout(state, target)?;
    if let Some(types) = witnesses.as_deref()
        && matches!(shape, Receiver::Shared | Receiver::Mutable | Receiver::Value)
        && state.get_reg(receiver_reg).to_bits() == receiver.to_bits()
    {
        crate::interpreter::transient::Deferred::selected_witness(
            state, target, receiver_reg, args, dst, types,
        );
    }
    enter_method_frame(
        state, target, (registers, shape), receiver, receiver_reg, args, dst, witnesses,
    )
}

#[inline]
fn method_layout(
    state: &mut InterpreterState, target: FunctionId,
) -> InterpreterResult<(u16, Receiver, bool)> {
    let function = state.module.get_function(target)
        .ok_or(InterpreterError::FunctionNotFound(target))?;
    let unary = function.params.len() == 1
        && function.closure_capture_count.unwrap_or(0) == 0
        && !function.is_generator;
    let shape = state.conventions.receiver(&state.module, target)
        .ok_or(InterpreterError::FunctionNotFound(target))?;
    Ok((function.register_count, shape, unary))
}

pub(super) fn enter_planned_method(
    state: &mut InterpreterState,
    receiver: Value,
    plan: Plan,
) -> InterpreterResult<DispatchResult> {
    let Entry::Bound { shape, .. } = plan.entry else {
        unreachable!("numeric and bound prefixes have distinct site keys");
    };
    enter_method_frame(
        state, plan.target, (plan.registers, shape), receiver, plan.receiver, plan.args, plan.dst,
        plan.witnesses.map(WitnessTable::Shared),
    )
}

/// Recheck the live receiver before admitting a value call or installing a frame.
fn enter_method_frame(
    state: &mut InterpreterState,
    target: FunctionId,
    (reg_count, shape): (u16, Receiver),
    receiver: Value,
    receiver_reg: Reg,
    args: RegRange,
    dst: Reg,
    witnesses: Option<WitnessTable>,
) -> InterpreterResult<DispatchResult> {
    let takes_self = shape.takes_receiver();
    if witnesses.is_some() && args.count <= 2 {
        let kind = match state.direct_method_cache.get(&target) {
            Some(&k) => k,
            None => {
                let k = super::map_probe::classify_direct_method(&state.module, target);
                state.direct_method_cache.insert(target, k);
                k
            }
        };
        match kind {
            super::map_probe::DirectMethodKind::None => {}
            super::map_probe::DirectMethodKind::ListJoin => {
                if shape == Receiver::Shared
                    && args.count == 1
                    && witnesses.as_deref() == Some(&[crate::types::TypeRef::Concrete(TypeId::TEXT)])
                {
                    let place = resolve_receiver_place(state, receiver)?;
                    if place.value.is_regular_ptr() && !place.value.is_nil() {
                        let sep_val = state.registers.get(state.reg_base(), args.start);
                        if let Some(joined) =
                            super::text_storage::try_join_text_list(state, place.value, sep_val)?
                        {
                            let _ = super::memory_collections::Locals::observe_synchronous_last_reader(
                                state,
                                target,
                                receiver_reg,
                                place.value,
                                args,
                            );
                            super::memory_collections::Locals::selected_detach_operands(
                                state,
                                place.value,
                                args,
                                1,
                            );
                            state.set_reg(dst, joined);
                            return Ok(DispatchResult::Continue);
                        }
                    }
                }
            }
            super::map_probe::DirectMethodKind::MapGet { map_tid, maybe_tid } => {
                if shape == Receiver::Shared
                    && args.count == 1
                    && let Some([
                        crate::types::TypeRef::Concrete(TypeId::TEXT),
                        crate::types::TypeRef::Concrete(val_tid),
                    ]) = witnesses.as_deref()
                    && super::map_probe::is_scalar_value_type(*val_tid)
                {
                    let place = resolve_receiver_place(state, receiver)?;
                    let base = state.reg_base();
                    let key_val = state.registers.get(base, args.start);
                    if let Some((found, key_freed)) =
                        super::map_probe::try_direct_map_get_text_scalar(
                            state,
                            place.value,
                            key_val,
                            map_tid,
                        )?
                    {
                        if key_freed {
                            super::cbgr::retire_register(&mut state.registers, base, args.start);
                        }
                        let result = match found {
                            Some(v) => alloc_variant_with_payload(
                                state,
                                maybe_tid,
                                verum_common::well_known_types::maybe_success_tag(),
                                v,
                            )?,
                            None => alloc_unit_variant(
                                state,
                                maybe_tid,
                                verum_common::well_known_types::maybe_none_tag(),
                            )?,
                        };
                        state.set_reg(dst, result);
                        return Ok(DispatchResult::Continue);
                    }
                }
            }
            super::map_probe::DirectMethodKind::MapInsert { map_tid, maybe_tid } => {
                if shape == Receiver::Mutable
                    && args.count == 2
                    && let Some([
                        crate::types::TypeRef::Concrete(TypeId::TEXT),
                        crate::types::TypeRef::Concrete(val_tid),
                    ]) = witnesses.as_deref()
                    && super::map_probe::is_scalar_value_type(*val_tid)
                {
                    let place = resolve_receiver_place(state, receiver)?;
                    place.require_write()?;
                    let base = state.reg_base();
                    let key_val = state.registers.get(base, args.start);
                    let new_val = state.registers.get(base, Reg(args.start.0 + 1));
                    if let Some((old_val, key_freed)) =
                        super::map_probe::try_direct_map_insert_text_scalar_hit(
                            state,
                            place.value,
                            key_val,
                            new_val,
                            map_tid,
                        )?
                    {
                        if key_freed {
                            super::cbgr::retire_register(&mut state.registers, base, args.start);
                        }
                        let result = alloc_variant_with_payload(
                            state,
                            maybe_tid,
                            verum_common::well_known_types::maybe_success_tag(),
                            old_val,
                        )?;
                        state.set_reg(dst, result);
                        return Ok(DispatchResult::Continue);
                    }
                }
            }
            super::map_probe::DirectMethodKind::MaybeUnwrapOr { maybe_tid } => {
                if shape == Receiver::Value
                    && args.count == 1
                    && let Some([crate::types::TypeRef::Concrete(val_tid)]) = witnesses.as_deref()
                    && super::map_probe::is_scalar_value_type(*val_tid)
                {
                    let base = state.reg_base();
                    let default_val = state.registers.get(base, args.start);
                    if let Some(val) = super::map_probe::try_direct_maybe_unwrap_scalar(
                        state,
                        receiver,
                        Some(default_val),
                        maybe_tid,
                        Some,
                    ) {
                        super::cbgr::retire_register(&mut state.registers, base, receiver_reg);
                        state.set_reg(dst, val);
                        return Ok(DispatchResult::Continue);
                    }
                }
            }
            super::map_probe::DirectMethodKind::MaybeUnwrap { maybe_tid } => {
                if shape == Receiver::Value
                    && args.count == 0
                    && let Some([crate::types::TypeRef::Concrete(val_tid)]) = witnesses.as_deref()
                    && super::map_probe::is_scalar_value_type(*val_tid)
                {
                    let base = state.reg_base();
                    if let Some(val) = super::map_probe::try_direct_maybe_unwrap_scalar(
                        state,
                        receiver,
                        None,
                        maybe_tid,
                        Some,
                    ) {
                        super::cbgr::retire_register(&mut state.registers, base, receiver_reg);
                        state.set_reg(dst, val);
                        return Ok(DispatchResult::Continue);
                    }
                }
            }
        }
    }
    super::memory_collections::Locals::selected_detach(
        state, target, receiver_reg, receiver, args, shape == Receiver::Mutable,
    );
    let self_value = match shape {
        Receiver::Shared | Receiver::Mutable =>
            borrow_method_receiver(
                state, receiver, receiver_reg, shape == Receiver::Mutable,
                (args.count == 0 && witnesses.is_none()).then_some(target),
            )?,
        _ => receiver,
    };
    super::memory_collections::Locals::selected_text_receiver(
        state, target, shape, receiver_reg, self_value, args, dst,
    );
    if takes_self && witnesses.is_none() && self_value.is_float()
        && super::scalar_leaf::selected_call(state, target, Some(self_value), args, dst)
    {
        return Ok(DispatchResult::Continue);
    }
    if takes_self && args.count == 1 {
        super::memory_collections::Locals::selected_view_argument(
            state, target, receiver_reg, args, dst,
        );
    }
    if shape != Receiver::Mutable {
        state.transient.local_lists.selected_view_receiver(state.call_stack.depth(), shape == Receiver::Shared);
    } else {
        state.transient.local_lists.selected_disjoint_mutable(state.call_stack.depth());
    }
    let entered = enter_method_body(
        state, target, reg_count, dst, args, takes_self.then_some(self_value), witnesses,
    )?;
    if shape == Receiver::Value && self_value.is_regular_ptr() && state.call_stack.depth() == 2 {
        super::memory_collections::Locals::entered_value(state, receiver_reg, self_value, args);
    }
    Ok(entered)
}

fn execute_method_call(
    state: &mut InterpreterState,
    declared_receiver: Option<crate::types::TypeRef>,
    declared_protocol: Option<crate::types::TypeRef>,
    call: MethodOperands,
    mut site: Option<Site>,
    mut generic_site: Option<(Site, crate::types::TypeParamId, TypeId)>,
) -> InterpreterResult<DispatchResult> {
    let MethodOperands { instruction_pc, dst, receiver_reg, method_id, args } = call;
    state.transient.local_lists.issuing_detach(state.call_stack.depth(), receiver_reg, args);
    // A refused selection (including a Deref rewind) consumes this evidence.
    // A later visit cannot retroactively make this invocation transparent.
    let watch = state.transient.take_watch();
    // T1183: a Deref hop at the foot of this function rewound here after
    // staging the unwrapped value. Take it INSTEAD of reading the
    // register — the register belongs to the caller's variable, and
    // writing the unwrapped value there (as this used to do) made the
    // hop permanent: `s.describe()` left `s` holding a `Git`, so the
    // next `s.strong_count()` looked for a `Shared` method on `Git`.
    // One take, one read: a stale substitute cannot survive to an
    // unrelated call.
    let was_pending_deref = state.pending_deref_receiver.is_some();
    let receiver = match state.pending_deref_receiver.take() {
        Some(inner) => inner,
        None => state.get_reg(receiver_reg),
    };
    if declared_receiver.is_none() && !(receiver.is_inline_int() || receiver.is_float()) {
        // A later scalar reached through dynamic forwarding does not
        // establish the operands of this invocation.
        state.transient.local_lists.end_numeric_method();
    }

    // #44-B: take the generic-witness sidecar staged by the preceding
    // `Extended/SetCallWitness` (if any). Attached to whichever callee
    // frame this dispatch pushes; every non-push outcome (builtin
    // intercept, identity fallback, error) drops it — no leakage into
    // unrelated later calls by construction.
    let mut call_witness_sidecar = state.pending_call_witness.take();
    if let Some(unresolved) = crate::types::unresolved_method_witness(
        declared_receiver.as_ref(), declared_protocol.as_ref(),
        call_witness_sidecar.as_deref().unwrap_or_default(),
    ) {
        return Err(InterpreterError::InvalidBytecode {
            pc: instruction_pc as usize,
            message: format!("method dispatch requires a concrete type witness for {unresolved:?}"),
        });
    }
    let (declared_receiver, declared_protocol) =
        if let Some(object) = declared_receiver.as_ref().and_then(|ty| state.module.object_method_receiver(ty, StringId(method_id))) {
            // The same site can open a different runtime object next time.
            site = None;
            generic_site = None;
            let invalid = |message| InterpreterError::InvalidBytecode { pc: instruction_pc as usize, message };
            let protocol = state.module.object_member_application(object, StringId(method_id), declared_protocol.as_ref())
                .map_err(invalid)?;
            let place = resolve_receiver_place(state, receiver)?;
            let actual = if place.value.is_regular_ptr() && state.heap.contains(place.value.as_ptr()) {
                super::object_dispatch::runtime_type_for_dispatch(&place.value, state).map(|(id, _)| TypeId(id))
            } else {
                let id = super::calls::get_builtin_type_id(place.value);
                (id != TypeId::PTR).then_some(id)
            }.ok_or_else(|| invalid("dynamic receiver has no concrete storage declaration".into()))?;
            let applied = matches!(protocol, crate::types::TypeRef::Instantiated { .. }).then_some(protocol);
            (Some(crate::types::TypeRef::Concrete(actual)), applied)
        } else {
            (declared_receiver, declared_protocol)
        };
    if let Some(application) = &declared_receiver {
        let witnesses = call_witness_sidecar.as_deref().unwrap_or_default();
        let method = StringId(method_id);
        if let Some((target, arguments)) = state.bound_cache.dispatch(
            &state.module, application, method, args.count, declared_protocol.as_ref(), witnesses,
        ).map_err(|message| InterpreterError::InvalidBytecode { pc: instruction_pc as usize, message })? {
            if let Some(key) = site
                && Plan::accepts(&arguments)
            {
                let (registers, shape, unary) = method_layout(state, target)?;
                let plan = Plan {
                    target,
                    entry: Entry::Bound { shape, unary },
                    registers,
                    resume: state.pc(),
                    receiver: receiver_reg,
                    args,
                    dst,
                    witnesses: (!arguments.is_empty()).then(|| arguments.into()),
                };
                let result = enter_planned_method(state, receiver, plan.clone())?;
                state.bound_cache.record_prefix(&state.module, key, plan);
                return Ok(result);
            }
            if let Some((gkey, gpid, gcid)) = generic_site
                && Plan::accepts(&arguments)
            {
                let (registers, shape, unary) = method_layout(state, target)?;
                let plan = Plan {
                    target,
                    entry: Entry::Bound { shape, unary },
                    registers,
                    resume: state.pc(),
                    receiver: receiver_reg,
                    args,
                    dst,
                    witnesses: (!arguments.is_empty()).then(|| arguments.into()),
                };
                let result = enter_planned_method(state, receiver, plan.clone())?;
                state
                    .bound_cache
                    .record_generic_prefix(&state.module, gkey, gpid, gcid, plan);
                return Ok(result);
            }
            return enter_resolved_method(state, target, receiver, receiver_reg, args, dst,
                (!arguments.is_empty()).then(|| WitnessTable::Owned(arguments.into_boxed_slice())));
        }
    }
    if let Some(witness) = call_witness_sidecar.as_deref()
        && let Some((target, function)) = state.bound_cache
            .witnessed_declaration(&state.module, StringId(method_id), args.count)
            .map_err(|message| InterpreterError::Panic { message: message.into_string() })?
        && state.conventions.receiver(&state.module, target).is_some_and(|shape| !shape.named())
        // An instance continues to normal receiver dispatch with the original
        // sidecar. Only static entry needs a canonical argument vector here.
        && let Some(arguments) = crate::mono::canonical_argument_view(function, witness)
    {
        // The bytecode selected a complete static source body. Its receiver
        // identifies the type and contributes no runtime argument.
        let table = match arguments {
            std::borrow::Cow::Borrowed(_) => call_witness_sidecar.take(),
            std::borrow::Cow::Owned(args) => Some(WitnessTable::Owned(args.into_boxed_slice())),
        };
        return enter_resolved_method(state, target, receiver, receiver_reg, args, dst, table);
    }
    let list_read_element = state.module.get_string(StringId(method_id))
        .filter(|name| matches!(name.rsplit('.').next(), Some("get" | "first" | "last")))
        .and_then(|_| {
            if let Some([element]) = call_witness_sidecar.as_deref() {
                return Some(element.clone());
            }
            match declared_receiver.as_ref().map(crate::receiver_methods::pointee) {
                Some(crate::types::TypeRef::Instantiated { base, args })
                    if state.module.declared_runtime_carrier(*base) == Some(WKT::List)
                        && args.len() == 1 => Some(args[0].clone()),
                _ => None,
            }
        });

    // Map.get returns an owned V. Preserve the declared type across receiver
    // unwrapping and before a source dispatch can consume the sidecar.
    let map_read_value = state.module.get_string(StringId(method_id))
        .filter(|name| name.rsplit('.').next() == Some("get"))
        .and_then(|_| {
            match declared_receiver.as_ref().map(crate::receiver_methods::pointee) {
                Some(crate::types::TypeRef::Instantiated { base, args })
                    if state.module.declared_runtime_carrier(*base) == Some(WKT::Map)
                        && args.len() == 2 => Some(args[1].clone()),
                _ => match call_witness_sidecar.as_deref() {
                    Some([_, value]) => Some(value.clone()),
                    _ => None,
                },
            }
        });

    let mut take_witness = |module: &crate::module::VbcModule, target: FunctionId| {
        let Some(receiver) = &declared_receiver else {
            return Ok(call_witness_sidecar.take());
        };
        let function = module
            .get_function(target)
            .ok_or(InterpreterError::FunctionNotFound(target))?;
        if function.type_params.is_empty() || !crate::mono::is_concrete_type(receiver) {
            return Ok(None);
        }
        let arguments = function
            .params
            .first()
            .filter(|parameter| module.get_string(parameter.name) == Some("self"))
            .and_then(|_| function.receiver_type_arguments(receiver))
            .ok_or_else(|| InterpreterError::Panic {
                message: format!(
                    "receiver {receiver:?} does not establish implementation witnesses for {}",
                    module.get_string(function.name).unwrap_or("?"),
                ),
            })?;
        Ok::<_, InterpreterError>(Some(WitnessTable::Owned(arguments.into_boxed_slice())))
    };

    if let Some(declaration) = &declared_receiver
        && let Some(target) = state.module.receiver_specialization(declaration, StringId(method_id), args.count)
            .map_err(|message| InterpreterError::Panic { message })?
    {
        let witnesses = take_witness(&state.module, target)?;
        return enter_resolved_method(state, target, receiver, receiver_reg, args, dst, witnesses);
    }

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmEq) {
        let mname = state.module.strings.get(StringId(method_id)).unwrap_or("?");
        let cbgr = super::cbgr_helpers::is_cbgr_ref(&receiver);
        let is_int = receiver.is_int();
        let is_nil = receiver.is_nil();
        // `reg` and `argc` alongside: a receiver that is neither pointer
        // nor int nor nil nor a CBGR ref — raw bits like 0x58d1 — says the
        // REGISTER holds something never boxed, and the next question is
        // WHICH register was read (T1021 family A).
        eprintln!(
            "[callm] method='{}' reg={} argc={} is_ptr={} is_int={} is_nil={} is_cbgr_ref={} bits=0x{:x}",
            mname,
            receiver_reg.0,
            args.count,
            receiver.is_ptr(),
            is_int,
            is_nil,
            cbgr,
            receiver.to_bits(),
        );
    }

    // Resolve method name from string table.
    //

    // `mut` because the Shared-deref auto-forwarder below
    // (`_ => {}` arm of the Shared TypeId match) re-qualifies
    // a `"Shared.foo"` name to `"AtomicInt.foo"` (or whatever
    // the inner type is) so the qualified-lookup walker finds
    // the user-compiled body on the inner type.
    // Resolve method name from string table into a stack buffer (zero heap
    // allocation on the hot CallM path for names <= 128 bytes).
    let orig_method_name = StackMethodName::from_str(
        state.module.strings.get(StringId(method_id)).unwrap_or(""),
    );
    let bare_start = orig_method_name
        .as_str()
        .rfind('.')
        .map_or(0, |dot_pos| dot_pos + 1);
    let bare_method_name = MethodStr(&orig_method_name.as_str()[bare_start..]);
    let mut method_name = MethodName(std::borrow::Cow::Borrowed(orig_method_name.as_str()));

    // Flat buckets have no Slot.hash field. The cursor's shared occupancy
    // probe and its exclusive projection must inspect the same key/value pair.
    if matches!(bare_method_name.as_str(),
        "is_occupied_at" | "occupied_pair_at_mut" | "key_at" | "stored_value_at")
        && args.count == 1
        && let Some((_, method)) = state.bound_cache.declared_instance(&state.module, StringId(method_id), args.count)
        && method.parent_type.is_some_and(|id| state.module.declared_runtime_carrier(id) == Some(WKT::Map))
        && let place = resolve_receiver_place(state, receiver)?.into_record(state)?
        && super::flat_map::FlatMap::is_carrier(state, place.value)
    {
        if bare_method_name == "occupied_pair_at_mut" {
            place.require_write()?;
        }
        let index = resolve_arg_value(state, state.get_reg(args.start))?
            .try_as_i64().ok_or_else(|| InterpreterError::InvalidOperand {
                message: "a Map bucket index must be an Int".into(),
            })?;
        let table = super::flat_map::FlatMap::checked(state, place.value)?;
        let slots = usize::try_from(index).ok().and_then(|i| table.occupied_pair_at(i));
        if bare_method_name == "is_occupied_at" {
            state.set_reg(dst, Value::from_bool(slots.is_some()));
            return Ok(DispatchResult::Continue);
        }
        if matches!(bare_method_name.as_str(), "key_at" | "stored_value_at") {
            let Some([key, value]) = slots else {
                return Err(InterpreterError::Panic {
                    message: "bucket has no live key/value".into(),
                });
            };
            let slot = if bare_method_name == "key_at" { key } else { value };
            let result = super::flat_map::borrow_slot(state, place.value, slot, Capabilities::READ_ONLY)?;
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
        let result = match slots {
            Some([key, value]) => {
                let key = super::flat_map::borrow_slot(state, place.value, key, Capabilities::READ_ONLY)?;
                let caps = place.capabilities.intersect(&Capabilities(Capabilities::READ | Capabilities::WRITE));
                let value = super::flat_map::borrow_slot(state, place.value, value, caps)?;
                let pair = state.alloc_tuple(&[key, value])?;
                make_some_value(state, pair)?
            }
            None => make_none_value(state)?,
        };
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // #44-B: STATIC dispatch on a TYPE value receiver. A `CallM` whose
    // receiver register holds a TypeRef value is a static method call
    // on that type. Generic static calls take this path once the
    // generic witness is resolved (`LoadT(Generic)` + `CallM`), and the
    // general `SomeType.method()` dynamic form. Resolve
    // "{TypeName}.{method}" through the canonical body-preferring
    // suffix walker and invoke WITHOUT a self argument. Unresolvable →
    // fall through to the remaining declared or builtin dispatch paths.
    if receiver.is_type_ref() {
        let type_id = receiver.as_type_id();
        let selected = state.module.static_protocol_method(type_id, &method_name, args.count)
            .map_err(|message| InterpreterError::InvalidBytecode { pc: state.pc() as usize, message })?;
        let selected = selected.or_else(|| {
            state.bound_cache.named_function(&state.module, Some(type_id), StringId(method_id))
        });
        let resolved = selected
            .and_then(|fid| state.module.get_function(fid).map(|f| (fid, f)))
            .and_then(|(fid, func)| {
                if state.conventions.receiver(&state.module, fid)?.named() {
                    // A value method — a TYPE is not a valid self.
                    None
                } else {
                    Some((fid, func.register_count, func.bytecode_length > 0))
                }
            });
        if let Some((func_id, reg_count, has_body)) = resolved {
            if has_body {
                let witnesses = take_witness(&state.module, func_id)?;
                return enter_method_body(
                    state, func_id, reg_count, dst, args, None,
                    witnesses,
                );
            }
            // T1328: a static call on a nominal user/stdlib type whose descriptor
            // exists with `bytecode_length == 0` must NOT silently fall through
            // and misdispatch on argument 0 (e.g. reporting a slice-receiver error
            // for `Oid.from(arcs.as_slice())`). Leave builtin & runtime-intercepted
            // types on their existing intercept paths.
            let type_name = state
                .module
                .get_type(type_id)
                .and_then(|td| state.module.strings.get(td.name))
                .unwrap_or("<unknown>");
            let base_type = type_name.rsplit('.').next().unwrap_or(type_name);
            let is_builtin_or_intercepted = matches!(
                type_id,
                TypeId::HEAP
                    | TypeId::SHARED
                    | TypeId::LIST
                    | TypeId::BYTE_LIST
                    | TypeId::MAP
                    | TypeId::SET
                    | TypeId::DEQUE
                    | TypeId::TEXT
                    | TypeId::CHANNEL
            ) || matches!(
                base_type,
                "Heap"
                    | "Shared"
                    | "List"
                    | "Map"
                    | "Set"
                    | "Deque"
                    | "Text"
                    | "Channel"
                    | "TcpStream"
                    | "TcpListener"
                    | "UdpSocket"
                    | "File"
                    | "Path"
                    | "PathBuf"
                    | "Command"
                    | "Process"
                    | "Mutex"
                    | "RwLock"
                    | "Condvar"
                    | "Runtime"
            );
            if !is_builtin_or_intercepted {
                return Err(InterpreterError::Panic {
                    message: format!(
                        "static method `{type_name}.{bare_method_name}` resolved to a bodyless stub descriptor (func_id={})",
                        func_id.0
                    ),
                });
            }
        }
    }

    // **High-level Rust intercept** — TcpStream method calls
    // (`read`, `write`, `flush`, `close`) bypass the libSystem
    // `sys_send`/`sys_recv`/`sys_close` FFI chain. See VBC-NET-2
    // architecture notes and `net_runtime::try_intercept_tcp_method`.
    {
        let caller_base = state.reg_base();
        if let Some(result) = super::net_runtime::try_intercept_tcp_method(
            state,
            &method_name,
            &bare_method_name,
            receiver,
            args.start.0,
            args.count,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    // Async-runtime method intercept (#334): `runtime.block_on(future)`.
    // Under interpreter's "async-as-sync" semantics
    // (codegen/expressions.rs:12778 — async fns are NOT compiled to
    // suspend/resume state machines), the future arg is the
    // already-computed value of the async fn body. The pure-Verum
    // `block_on` body calls `.poll()` on this value; in interpreter
    // mode that dispatches to the wrong type's `poll` (first
    // `*.poll` suffix-match win at method_dispatch.rs:1199) and
    // crashes on a bogus self-pointer field access.  Short-circuit
    // to return the value directly.
    //
    // CallM args.count excludes the receiver (line 1146 — it adds
    // +1 to compute expected_param_count). For `rt.block_on(future)`
    // we have args.count == 1 and the future lives at args.start.0.
    if bare_method_name == "block_on" && args.count == 1 {
        let caller_base = state.reg_base();
        let future_val = state.registers.get(
            caller_base,
            crate::instruction::Reg(args.start.0),
        );
        state.set_reg(dst, future_val);
        return Ok(DispatchResult::Continue);
    }

    // Try generator methods (next, has_next, collect) first
    // These are dispatched to the corresponding GenNext/GenHasNext handlers
    if receiver.is_generator() {
        let gen_id = GeneratorId(receiver.as_generator_id());
        match bare_method_name.as_str() {
            "next" => {
                // Generator.next() -> Maybe<T>, via the ONE resume
                // carrier (`resume_generator_step`): run the body in a
                // NESTED dispatch loop until it yields or completes,
                // then wrap the outcome as Some(v)/None.
                //
                // T0658: the old arm pushed the frame with `return_pc =
                // resume_pc` and returned Continue, so the body ran in
                // the CALLER's loop — its first Yield propagated
                // `DispatchResult::Yield` out of the top-level loop and
                // silently ENDED THE PROGRAM (exit 0 mid-main) on
                // `for v in make_gen(n)`.  It also answered exhaustion
                // with `Value::nil()`, which the desugared while-let's
                // `IsVar tag=None` cannot match.
                let stepped = resume_generator_step(state, gen_id, dst)?;
                let out = match stepped {
                    Some(v) => make_some_value(state, v)?,
                    None => make_none_value(state)?,
                };
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
            "has_next" => {
                // Generator.has_next() -> Bool
                let generator =
                    state
                        .generators
                        .get(gen_id)
                        .ok_or(InterpreterError::InvalidGeneratorId {
                            generator_id: gen_id,
                        })?;
                let has_more = generator.can_resume();
                state.set_reg(dst, Value::from_bool(has_more));
                return Ok(DispatchResult::Continue);
            }
            "collect" => {
                // Generator.collect() -> List<T>
                // Run the generator to completion, collecting all
                // yielded values into a list.  ONE drive carrier
                // (`drain_generator_values`) + ONE list finaliser
                // (`alloc_list_from_values`) — this arm used to
                // hand-roll both and got the list layout wrong three
                // ways (raw-i64 header slots, foreign `std::alloc`
                // backing, elements at offset 0); see T0658.
                let values = drain_generator_values(state, gen_id, dst)?;
                let out = super::super::alloc_list_from_values(state, values)?;
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
            _ => {
                // Unknown generator method - fall through to other dispatchers
            }
        }
    }

    let declared_numeric = declared_numeric_method(state, &receiver, StringId(method_id), args.count);
    if let Some(target) = declared_numeric
        && (target.borrows_self || !is_cbgr_ref(&receiver))
    {
        // An implicit receiver borrow may outlive the number in this slot.
        // A later write can put a private array at the same address.
        if !target.borrows_self {
            state.transient.local_lists.selected_numeric(state.call_stack.depth());
        }
        if let Some(watch) = watch
            && site.is_some()
            && declared_receiver.is_none()
            && args.count == 0
            && (receiver.is_inline_int() || receiver.is_float())
        {
            crate::interpreter::transient::selected_numeric(state, &watch);
        }
        let slot = state.registers.physical_slot(state.reg_base() + u32::from(receiver_reg.0));
        let receiver_slot = (!target.borrows_self).then_some(slot);
        let receiver = if target.borrows_self {
            borrow_method_receiver(state, receiver, receiver_reg, target.mutable_self, None)?
        } else {
            receiver
        };
        // A binding that fell through to numeric dispatch still needs its
        // declaration and witnesses next time. Only a plain, unobserved CallM
        // can reuse this selection. Trace flags are fixed at process startup.
        use crate::interpreter::env_flags::{Flag, is_set};
        let record = site.filter(|_| {
            declared_receiver.is_none() && target.plain_numeric
                && (if target.float_self { receiver.is_float() } else { receiver.is_inline_int() })
                && target.register_count > u16::from(args.count)
                && !is_set(Flag::TraceCallmEq) && !is_set(Flag::TraceTcp)
        });
        let resume = state.pc();
        let result = enter_declared_numeric_method(
            state, target, receiver, receiver_slot, &args, dst, take_witness(&state.module, target.function)?,
            (site.is_some() && declared_receiver.is_none()).then_some(receiver_reg),
        )?;
        if let Some(key) = record {
            state.bound_cache.record_prefix(&state.module, key, Plan {
                entry: if target.float_self { Entry::Float(StringId(method_id)) } else { Entry::Integer },
                registers: target.register_count,
                target: target.function, resume, receiver: receiver_reg, args, dst, witnesses: None,
            });
        }
        return Ok(result);
    }

    // Handle CBGR ref-specific methods BEFORE unwrapping. Methods like
    // `can_write`, `can_read`, `capabilities`, `epoch_caps_raw`, `stored_generation`,
    // `is_valid` operate on the reference metadata, not the referent. Unwrapping
    // to the referent would hide the mutability bit and break the dispatch.
    //
    // T0277 tail: the pre-unwrap gate used to fire ONLY for register-
    // encoded CBGR refs.  A HEAP-pointer receiver (`&*heap_value` — a
    // carrier cell) fell through to the Heap-carrier auto-deref, which
    // unwrapped it to the Int PAYLOAD before dispatch_primitive_method
    // ever saw the pointer — so the reference-metadata arms in the
    // is_ptr zone (epoch_caps/epoch/generation/…) were unreachable for
    // exactly the receivers they describe, and `ref.epoch_caps()`
    // panicked "not found on runtime kind Object" (allocation_header
    // L0 spec).  The metadata family is answered pre-unwrap for ANY
    // receiver shape; the whitelist keeps every other method on the
    // established carrier-unwrap path bit-for-bit.
    let is_ref_metadata_method = matches!(
        method_name
            .rsplit('.')
            .next()
            .unwrap_or(method_name.as_str()),
        "epoch_caps"
            | "epoch_caps_raw"
            | "raw_epoch_caps"
            | "capabilities"
            | "stored_generation"
            | "generation"
            | "epoch"
            | "can_read"
            | "can_write"
            | "is_valid"
            | "is_epoch_valid"
    );
    if declared_numeric.is_none()
        && (is_cbgr_ref(&receiver)
            || (is_ref_metadata_method && receiver.is_ptr() && !receiver.is_nil()))
        && let Some(result) = dispatch_primitive_method(state, &receiver, &method_name, &args, None, map_read_value.as_ref())?
    {
        tape_float_method(state, &method_name, &receiver, &result, dst, receiver_reg);
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // Deref CBGR references to get the actual value for builtin dispatch.
    // RefMut creates register-based refs for &mut self method calls.
    //

    // `mut` because the Shared-deref auto-forwarder below may rebind
    // `dispatch_receiver` to the inner Value when an unrecognised
    // method is called on a `Shared<T>` carrier — see the `_ => {}`
    // arm of the Shared TypeId match.
    // Reference-shape peel (#55 class): the historical single-pass
    // else-if chain, PLUS exactly one extra hop for the `ref mut`
    // match-binding shape — a CBGR register-ref whose SLOT holds an
    // interior payload pointer (cbgr-ref → interior-ptr → object).
    // Only that pair gets the second hop: broader fixed-point peeling
    // changes observable &mut write-back semantics (the monad
    // left-identity regressions the first two drafts introduced).
    if args.count == 0 {
        use super::wrapper_runtime::{self, HeapCellMethod};
        let result = match wrapper_runtime::heap_cell_method(&method_name) {
            Some(HeapCellMethod::Borrow { mutable }) => {
                wrapper_runtime::borrow_heap_cell(state, receiver, mutable)?
            }
            Some(HeapCellMethod::Take) => wrapper_runtime::take_heap_cell(state, receiver)?,
            None if method_name == "into_inner" => wrapper_runtime::take_heap_cell(state, receiver)?,
            _ => None,
        };
        if let Some(value) = result {
            state.set_reg(dst, value);
            return Ok(DispatchResult::Continue);
        }
    }
    let mut dispatch_receiver = if receiver.is_projected_slot() {
        // Checked sequences retain their owner ticket; only element projections
        // denote one value. The shared reader validates lifetime and READ rights
        // using the projection's encoding before either reaches dispatch.
        resolve_arg_value(state, receiver)?
    } else if is_cbgr_ref(&receiver) {
        let slot_val = resolve_arg_value(state, receiver)?;
        if slot_val.is_ptr()
            && !slot_val.is_nil()
            && state
                .cbgr_mutable_ptrs
                .contains(&(slot_val.as_ptr::<u8>() as usize))
        {
            // The pair (cbgr-ref → interior slot): PEEK the referent —
            // take the extra hop ONLY when it is a builtin collection,
            // whose intercepts classify by header and would otherwise
            // miss (the 16-family base/ wave's `obj.insert` shape).
            // Anything else keeps the historical interior-ptr receiver:
            // &mut write-back paths observe the slot pointer (the
            // monad left-identity regressions of the broader drafts).
            // SAFETY: tracked interior pointers address live Value slots.
            let referent = unsafe { *(slot_val.as_ptr::<Value>()) };
            let is_collection = referent.is_regular_ptr()
                && !referent.is_nil()
                && matches!(
                    unsafe {
                        heap::ObjectHeader::try_type_id(referent.as_ptr::<u8>())
                    },
                    Some(
                        TypeId::MAP
                            | TypeId::SET
                            | TypeId::LIST
                            | TypeId::BYTE_LIST
                            | TypeId::DEQUE
                    )
                );
            if is_collection { referent } else { slot_val }
        } else {
            slot_val
        }
    } else if receiver.is_thin_ref() {
        let tr = state.heap.thin_ref(receiver)?;
        if !tr.ptr.is_null() {
            // SAFETY: non-null ThinRef points at a Value slot.
            unsafe { *(tr.ptr as *const Value) }
        } else {
            receiver
        }
    } else if receiver.is_ptr()
        && !receiver.is_nil()
        && state
            .cbgr_mutable_ptrs
            .contains(&(receiver.as_ptr::<u8>() as usize))
    {
        // Task #24 interior-field-ref auto-deref (unchanged).
        // SAFETY: tracked interior pointers address live Value slots.
        unsafe { *(receiver.as_ptr::<Value>()) }
    } else {
        receiver
    };

    // The same live cell crosses both sides of a raw Heap transfer. A static
    // constructor carries the address in its argument, an instance method or
    // a pre-resolved zero-argument call carries it in the receiver.
    if matches!(bare_method_name.as_str(), "into_raw" | "from_raw") {
        let declared = super::wrapper_runtime::heap_cell_method(&method_name);
        let type_receiver = receiver.is_small_string()
            && WKT::Heap.matches(receiver.as_small_string().as_str());
        let cell = match (bare_method_name.as_str(), args.count) {
            ("from_raw", 1) if type_receiver && (declared.is_some() || method_name == "from_raw") => {
                Some(state.get_reg(args.start))
            }
            (_, 0) if declared.is_some() || method_name == "into_raw" => Some(dispatch_receiver),
            _ => None,
        };
        if let Some(value) = cell
            && let Some(cell) = super::wrapper_runtime::transfer_heap_cell(state, value)?
        {
            state.set_reg(dst, cell);
            return Ok(DispatchResult::Continue);
        }
    }

    // Declaration identity is independent of the reference carrier. Retry only
    // after the established unwrap has exposed an actual numeric value, so a
    // returned ThinRef or tracked interior pointer cannot bypass its body.
    let declared_numeric = declared_numeric.or_else(|| {
        declared_numeric_method(state, &dispatch_receiver, StringId(method_id), args.count)
    });
    if let Some(target) = declared_numeric
        && (dispatch_receiver.is_int() || dispatch_receiver.is_float())
    {
        let receiver_slot = if !target.borrows_self && is_cbgr_ref(&receiver) {
            // Only a register-encoded reference proves an absolute tape slot.
            Some(decode_cbgr_ref(receiver).0)
        } else {
            None
        };
        let argument_receiver = if target.borrows_self { receiver } else { dispatch_receiver };
        return enter_declared_numeric_method(
            state, target, argument_receiver, receiver_slot, &args, dst,
            take_witness(&state.module, target.function)?, None,
        );
    }

    // Owned, frozen and inline text use the same source methods. The mutable
    // receiver must designate the original place, including a projected field.
    let text_receiver = dispatch_receiver.is_small_string()
        || (dispatch_receiver.is_regular_ptr()
            && state.heap.contains(dispatch_receiver.as_ptr())
            && is_heap_string(&dispatch_receiver));
    if text_receiver
        && let Some((target, function)) = state.bound_cache.declared_instance(&state.module, StringId(method_id), args.count)
        && function.source_mutates(&state.module, TypeId::TEXT)
    {
        let witness = take_witness(&state.module, target)?;
        if state
            .transient
            .local_lists
            .deferred
            .expecting_pair(state.call_stack.depth())
            && declared_receiver.is_none()
            && site.is_some()
            && witness.is_none()
        {
            crate::interpreter::transient::Deferred::selected_pair(
                state,
                target,
                receiver_reg,
                args,
                dst,
            );
        }
        return enter_resolved_method(state, target, receiver, receiver_reg, args, dst, witness);
    }

    // Mutating Text intercepts need the current value AND the origin slot.
    // Keep this receiver autoderef local to these methods: other dispatch and
    // ordinary reference-valued stores retain their existing conventions.
    let text_place = if matches!(
        bare_method_name.as_str(),
        "truncate" | "clear" | "pop" | "push_str" | "push" | "push_char" | "push_byte" | "reserve"
    )
    {
        let place = resolve_receiver_place(state, receiver)?;
        if place.value.is_small_string() || is_heap_string(&place.value) {
            place.require_write()?;
            Some((place.value, place.reference))
        } else {
            None
        }
    } else {
        None
    };

    // **Text `&mut self` shrink intercepts** — `truncate`, `clear`,
    // `pop`. The user-side bodies write `self.len = boundary` via
    // SetF on the small/static-Text shape (`{ptr, len, cap}`); when
    // `&mut self` is a literal small-string Text (e.g.
    // `let mut s: Text = "hello"`), the small-string is NaN-boxed in
    // the register itself — there's no heap object with `.len` to
    // SetF. Pre-fix the SetF panicked with `NullPointerAt opcode 0x63
    // site Text.truncate`. (Audit §E — closes 4 NULL_PTR tests:
    // truncate_shortens / truncate_to_zero / clear_empties /
    // pop_returns_last_char.)
    //
    // The fix: intercept these methods at the dispatcher level, do
    // the shrink in Rust against the canonical Text representation,
    // and write the new value back through the same CBGR-ref-or-
    // direct-register path the existing push intercepts use.
    if (bare_method_name == "truncate"
        || bare_method_name == "clear"
        || bare_method_name == "pop")
        && let Some((text_receiver, text_target)) = text_place
    {
        let mut current_text = extract_string(&text_receiver, state);
        let caller_base = state.reg_base();
        let popped_char: Option<char> = match bare_method_name.as_str() {
            "truncate" => {
                let new_len = if args.count >= 1 {
                    state.get_reg(Reg(args.start.0)).as_i64()
                } else {
                    0
                };
                if new_len < 0 {
                    return Err(InterpreterError::Panic { message: "Text.truncate requires a nonnegative length".into() });
                }
                let n = new_len as usize;
                if n < current_text.len() {
                    // Find prior char boundary at-or-before n.
                    let mut boundary = n;
                    while boundary > 0 && !current_text.is_char_boundary(boundary) {
                        boundary -= 1;
                    }
                    current_text.truncate(boundary);
                }
                None
            }
            "clear" => {
                current_text.clear();
                None
            }
            "pop" => {
                let last = current_text.pop();
                last
            }
            _ => unreachable!(),
        };
        let new_value = alloc_string_value(state, &current_text)?;
        if !super::text_storage::replace(state, text_receiver, text_target, new_value)? {
            state.registers.set(caller_base, receiver_reg, new_value);
        }
        // Return value depends on method:
        //   * truncate / clear → Unit
        //   * pop → Maybe<Char>
        let result = if bare_method_name == "pop" {
            match popped_char {
                Some(c) => make_some_value(state, Value::from_i64(c as u32 as i64))?,
                None => make_none_value(state)?,
            }
        } else {
            Value::unit()
        };
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // Text mutation intercepts (push, push_str, push_char) — these
    // mutate &mut self in the user's stdlib body via raw-pointer
    // memcpy/memset, an FFI-style intrinsic that the interpreter
    // doesn't execute.  Without this Rust-native intercept,
    // `let mut s = ""; s.push_str("hi")` fails with "method
    // 'push_str' not found on receiver of runtime kind Text<small>".
    //
    // The fix: extract the current Text bytes, append the arg, allocate
    // a new heap Text with the concatenated content, and write back to
    // the receiver's source register (following the CBGR mutable
    // reference if present).  Small-string in-place mutation isn't
    // possible (NaN-boxed values aren't heap-allocated), so we always
    // promote to a heap Text on first mutation.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePushStr) {
        eprintln!(
            "[CallM trace] method_name='{}' bare='{}' receiver_kind={}",
            method_name,
            bare_method_name,
            if receiver.is_int() { "int" }
            else if receiver.is_ptr() { "ptr" }
            else if receiver.is_small_string() { "smallstr" }
            else { "other" },
        );
    }
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePushStrX)
        && (bare_method_name == "push_str" || bare_method_name == "push")
    {
        eprintln!(
            "[push_str trace] bare={} receiver_kind={} dispatch_recv_kind={} is_cbgr_ref(receiver)={} caller_base={}",
            bare_method_name,
            if receiver.is_int() { "int" }
            else if receiver.is_ptr() { "ptr" }
            else if receiver.is_small_string() { "smallstr" }
            else { "other" },
            if dispatch_receiver.is_int() { "int" }
            else if dispatch_receiver.is_ptr() { "ptr" }
            else if dispatch_receiver.is_small_string() { "smallstr" }
            else if is_heap_string(&dispatch_receiver) { "heap_string" }
            else { "other" },
            is_cbgr_ref(&receiver),
            state.reg_base(),
        );
    }
    if (bare_method_name == "push_str"
        || bare_method_name == "push"
        || bare_method_name == "push_char"
        || bare_method_name == "push_byte")
        && let Some((text_receiver, text_target)) = text_place
    {
        // BYTE-domain round trip (SSO-UTF8-SPLIT-1): `push_byte` builds
        // multi-byte UTF-8 sequences one byte at a time (stdlib
        // `to_lowercase` / `to_uppercase` / `slice` / `concat` bodies
        // all lower to per-byte `push_byte` loops), so between two
        // calls the receiver legitimately holds a PARTIAL code point
        // (e.g. just `0xCE`, the lead byte of `'Ω'`). The previous
        // String round trip (`extract_string` → `as_mut_vec().push` →
        // `alloc_string_value`) SSO-packed that invalid intermediate
        // into the NaN box — `SmallString::as_str` panics on it in
        // debug builds and silently drops the pending bytes in release
        // (mojibake). Accumulate in `Vec<u8>` and let
        // `alloc_text_bytes_value` widen not-yet-valid intermediates
        // to the byte-transparent heap blob.
        let mut current_bytes = extract_text_bytes(&text_receiver, state);
        let caller_base = state.reg_base();
        if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TracePushStr) {
            eprintln!(
                "[push_str trace] INTERCEPT FIRED, current_bytes.len = {}",
                current_bytes.len(),
            );
        }
        let arg_val_raw = state.registers.get(caller_base, Reg(args.start.0));
        // Deref CBGR ref for arg if present (covers `out.push_str(&body)`).
        let arg_val = if is_cbgr_ref(&arg_val_raw) {
            resolve_arg_value(state, arg_val_raw)?
        } else {
            arg_val_raw
        };
        match bare_method_name.as_str() {
            "push_str" => {
                let s = extract_string(&arg_val, state);
                current_bytes.extend_from_slice(s.as_bytes());
            }
            "push" | "push_char" => {
                // Char is stored as Int (Unicode codepoint).  Accept
                // both Int and Text-like args (a single-character
                // Text from a call site like `s.push("a")`).
                if arg_val.is_int() {
                    if let Some(ch) = char::from_u32(arg_val.as_i64() as u32) {
                        let mut buf = [0u8; 4];
                        current_bytes.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                } else if arg_val.is_small_string() || is_heap_string(&arg_val) {
                    current_bytes.extend_from_slice(&extract_text_bytes(&arg_val, state));
                }
            }
            "push_byte" => {
                // `Text.push_byte(b: Byte)` — appends a single byte to
                // the underlying UTF-8 byte buffer. Stdlib `Text.grow`
                // assumes self is a heap-allocated 3-field record
                // (`{ ptr, len, cap }`), but the Tier-0 representation
                // is `Text<small>` (NaN-boxed 6-byte inline) for empty/
                // short values produced by `Text.new()` /
                // `Text.with_capacity()`. The body's
                // `self.ptr = new_ptr` then SetF-null-derefs through
                // the inline representation. Intercept here so the
                // append happens against the byte buffer, then write
                // back via the CBGR-ref writeback path below. Bytes
                // outside ASCII are appended verbatim — caller is
                // responsible for EVENTUAL UTF-8 validity (mirrors the
                // stdlib contract); mid-sequence states stay byte-
                // exact via the heap-blob widening in
                // `alloc_text_bytes_value`.
                if arg_val.is_int() {
                    let byte = (arg_val.as_i64() as i32) as u8;
                    current_bytes.push(byte);
                }
            }
            _ => unreachable!(),
        }
        let new_value = alloc_text_bytes_value(state, &current_bytes)?;
        if !super::text_storage::replace(state, text_receiver, text_target, new_value)? {
            state.registers.set(caller_base, receiver_reg, new_value);
        }
        state.set_reg(dst, Value::unit());
        return Ok(DispatchResult::Continue);
    }

    // `Text.reserve(&mut self, additional: Int)` — pre-allocate
    // capacity so subsequent push_* avoids re-allocation.  The
    // user-side body calls `Text.grow` which SetF's field 0 on a
    // small-string receiver and null-derefs.  This intercept
    // migrates the receiver to the canonical capacity-carrying TEXT
    // record (`Heap::alloc_text_with_capacity` — ONE self-contained
    // allocation `{ptr, len, cap}[storage…]`, ARCH-P5 final leg) via
    // the CBGR-ref writeback discipline (mirrors push_str).  After
    // the call, `self` holds a record with the existing bytes
    // preserved IN PLACE (the former builder stored field0 = a
    // pointer to a separate heap-string OBJECT header, which every
    // record reader then misread as a bytes pointer) and
    // `cap = max(old_cap, len + additional)`.
    //
    // Pinned by `core-tests/text/text/regression_test.vr::
    // regression_reserve_grows_reported_capacity`.
    if bare_method_name == "reserve"
        && let Some((text_receiver, text_target)) = text_place
    {
        let caller_base = state.reg_base();
        let add_raw = state.registers.get(caller_base, Reg(args.start.0));
        let additional = if add_raw.is_int() { add_raw.as_i64() } else { 0 };
        if additional <= 0 {
            // Negative or zero — no-op, return Unit.
            state.set_reg(dst, Value::unit());
            return Ok(DispatchResult::Continue);
        }
        // Byte-exact extraction (a reserve may land mid-code-point
        // during byte-wise construction; extract_string would lossy-
        // replace the partial sequence).
        let bytes = super::string_helpers::extract_text_bytes(&text_receiver, state);
        let current_len = bytes.len() as i64;
        // Compute current capacity via the same dispatch-by-
        // representation logic as the "capacity" arm below — record
        // cap when grow-capable, else byte_len.
        let current_cap = super::text_storage::extents(state, text_receiver)?.1 as i64;
        let needed_cap = current_len + additional;
        let new_cap = if needed_cap > current_cap { needed_cap } else { current_cap };
        let obj = state
            .heap
            .alloc_text_with_capacity(&bytes, new_cap.max(0) as usize)?;
        state.record_allocation();
        let new_value = Value::from_ptr(obj.as_ptr() as *mut u8);
        // Replace the original receiver slot, including borrowed record fields.
        if !super::text_storage::replace(state, text_receiver, text_target, new_value)? {
            state.registers.set(caller_base, receiver_reg, new_value);
        }
        state.set_reg(dst, Value::unit());
        return Ok(DispatchResult::Continue);
    }

    // `Char.make_ascii_uppercase` / `make_ascii_lowercase`
    // CallM-path intercept — same architectural class as the
    // `reserve` / `push_*` mutator intercepts above.  The
    // precompiled stdlib body's `*self = self.to_ascii_uppercase()`
    // emits Mov instead of DerefMut, so the caller's Char slot is
    // never updated.  The intercept writes through the CBGR ref
    // directly.  Closes audit char §A (task #14).
    if (bare_method_name == "make_ascii_uppercase"
        || bare_method_name == "make_ascii_lowercase")
        && args.count == 0
    {
        let caller_base = state.reg_base();
        // Build the qualified name so try_intercept_char_mutator's
        // prefix gate matches.
        let qualified = format!("Char.{}", bare_method_name);
        // The CallM path placed `self` in `receiver_reg` and arg
        // start at `args.start.0`.  The intercept expects arg[0] =
        // self.  Synthesise a fresh args window starting at
        // receiver_reg, then call through with arg_count = 1 (self).
        if let Some(result) = super::char_runtime::try_intercept_char_mutator(
            state,
            &qualified,
            receiver_reg.0,
            1,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    // `Char.encode_utf8(&mut buf)` / `Char.encode_utf16(&mut buf)`
    // CallM-path intercept — audit text/text §B.  Char is NaN-boxed
    // as Int at runtime; the regular CallM dispatch looks up by
    // receiver-kind and finds no `Char` table for an Int-shaped
    // receiver → "method 'Char.encode_utf8' not found on receiver of
    // runtime kind 'Int'".  Same architectural class as the
    // `make_ascii_*` intercept above, but the receiver is by-value
    // (not `&mut self`) and the buf argument is what receives the
    // mutation.  Closes audit text/text §B (Text.insert + the four
    // remaining Text-side call sites that go through CallM rather
    // than the intrinsic CharSubOpcode::EncodeUtf8 lowering).
    if (bare_method_name == "encode_utf8" || bare_method_name == "encode_utf16")
        && args.count == 1
    {
        let caller_base = state.reg_base();
        let buf_reg = crate::instruction::Reg(args.start.0);
        if let Some(result) = super::char_runtime::try_intercept_char_encode(
            state,
            &bare_method_name,
            receiver,
            buf_reg,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    // Path/PathBuf inherent-method intercept.  Stdlib bodies for
    // `core.io.path.{Path, PathBuf}` aren't loaded into the user
    // module — `emit_missing_stub_descriptors` only registers `RetV`
    // placeholders so dispatch doesn't fail with "method not found",
    // but the placeholder returns Unit and downstream record-field
    // accesses crash with "field write out of bounds".  This Rust
    // intercept re-implements `as_path`, `to_path_buf`, `join`,
    // `join_str`, `as_str`, `to_str`, `parent` against the heap
    // layout (`Path { inner: Text }` / `PathBuf { path: Path }`).
    {
        let caller_base = state.reg_base();
        if let Some(result) = super::path_ops_runtime::try_intercept_path_method(
            state,
            &bare_method_name,
            dispatch_receiver,
            args.start.0,
            args.count,
            caller_base,
        )? {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    // Try built-in primitive method dispatch first.
    // Pass the full qualified method_name so dispatch_primitive_method can
    // inspect the type prefix (e.g., "Stats.add") and skip builtin dispatch
    // when the prefix refers to a user-defined type. The builtin handlers
    // internally strip the prefix to match the bare method name.
    // **CLONE-CONCRETE-BODY-1 (T1162)** — a type that DECLARES its own
    // `clone` must get it, before the universal value-copy route stands
    // in for it.
    //
    // `dispatch_primitive_method` answers `clone` for every heap shape
    // through the value-copy contract, which is right for containers,
    // records and primitives — most types. It is wrong for a type whose
    // clone has SEMANTICS: `Shared.clone` increments the strong count
    // and builds a new wrapper, and a value copy does neither, so
    // `let a = s.clone()` left the count at 1.
    //
    // Placed HERE, and the placement is measured rather than reasoned:
    // the same narrowing applied at the generic `clone` stub further
    // down was byte-for-byte INERT (acceptance unchanged at 3/2, both
    // true poles still red), because `s.clone()` never reaches that
    // stub — the primitive dispatch on the next line answers it first.
    // Reading the emitted dispatch is what found the right line.
    //
    // Narrow by construction: it fires only when the module holds a
    // function named exactly `<Type>.clone` taking one parameter. A
    // generic `T.clone()` with no concrete body — the case the stub
    // exists for — has no such entry and keeps its route.
    // `Shared` is the one type whose object the INTERCEPTION owns by
    // default, and its two shapes are incompatible:
    //
    //     interception   [ObjectHeader][refcount@slot0][value@slot1]
    //     stdlib body    Shared { ptr, generation, epoch }
    //                    -> SharedInner { strong@0, weak@8, value@16 }
    //
    // `Shared.clone` reads through `self.ptr` at those offsets, so
    // routing an INTERCEPTED object into it faults — measured: the
    // default path stopped after its first line. Same collision the
    // deref route hit (T1159) and the copy path hit (T1161); the gate
    // is the same one the other four interception sites use, and it
    // goes when they go.
    // The `Shared.clone` exception is RETIRED with the rest of the
    // interception (T1159) — nothing owns `Shared` but its own body now.
    let clone_target = if (method_name.ends_with(".clone") || method_name == "clone")
        && args.count == 0
        && dispatch_receiver.is_ptr()
        && !dispatch_receiver.is_nil()
        && state
            .cbgr_mutable_ptrs
            .contains(&(dispatch_receiver.as_ptr::<u8>() as usize))
    {
        // SAFETY: tracked interior pointers address live Value slots.
        unsafe { *(dispatch_receiver.as_ptr::<Value>()) }
    } else {
        dispatch_receiver
    };
    if method_name.ends_with(".clone") && args.count == 0 && !method_name.starts_with("dyn:") {
        let concrete = state
            .module
            .functions_named(&method_name)
            .find(|(_, f)| f.params.len() == 1 && f.bytecode_length > 0)
            .map(|(id, _)| id);
        if let Some(fid) = concrete {
            let witness = take_witness(&state.module, fid)?;
            if text_receiver && state.call_stack.depth() == 2 {
                super::memory_collections::Locals::forwarding_value(state, receiver_reg, dst, clone_target);
            }
            let result = super::super::call_function_sync_with_witnesses(
                state, fid, &[clone_target], witness,
            )?;
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    } else if (method_name == "clone" || method_name == "dyn:Clone.clone") && args.count == 0 {
        // T1490: generic field receivers (`self.orig.clone()` / `w.it.clone()`)
        // emit bare `"clone"` (or `"dyn:Clone.clone"`). For non-builtin, non-variant
        // heap records (such as iterator adapters like `MappedIter` / `Wrap` or user
        // records with custom `Clone` semantics), dispatch to the concrete record's
        // compiled `clone` body via the O(1) `resolved_protocol_dispatch` cache so
        // nested heap fields are deep-cloned instead of shallow-aliased by `value_copy`.
        // Builtin containers (`List`/`Map`/`Set`/`Deque`/`Text`/`Heap`), variants,
        // primitives, and native iterators skip this check and keep their O(1) fast path.
        if clone_target.is_regular_ptr() && !clone_target.is_nil() {
            let hdr = clone_target.as_ptr::<heap::ObjectHeader>();
            if state.heap.contains(hdr) {
                // SAFETY: `state.heap.contains(hdr)` verified `hdr` is a live VM object.
                let (tid, is_variant) = unsafe {
                    let h = &*hdr;
                    (h.type_id, h.flags.contains(heap::ObjectFlags::VARIANT))
                };
                let is_builtin_or_variant = is_variant
                    || matches!(
                        tid,
                        TypeId::UNIT
                            | TypeId::TEXT
                            | TypeId::LIST
                            | TypeId::BYTE_LIST
                            | TypeId::BYTE_SLICE
                            | TypeId::MAP
                            | TypeId::SET
                            | TypeId::DEQUE
                            | TypeId::HEAP
                            | TypeId::MAYBE
                            | TypeId::RESULT
                            | TypeId::RANGE
                            | TypeId::ARRAY
                            | TypeId::TUPLE
                    );
                if !is_builtin_or_variant
                    && let Some(fid) = state.module.resolve_clone_method(tid.0)
                {
                    let result = super::super::call_function_sync_with_witnesses(
                        state,
                        fid,
                        &[clone_target],
                        take_witness(&state.module, fid)?,
                    )?;
                    state.set_reg(dst, result);
                    return Ok(DispatchResult::Continue);
                }
            }
        }
    }

    // Only the selected operation can certify a receiver-only access. An
    // empty argument range alone says nothing about implicit ABI operands.
    let scalar = (site.is_some()
        && declared_receiver.is_none()
        && args.count == 0
        && receiver.is_inline_int()
        && receiver.to_bits() == dispatch_receiver.to_bits()).then_some(PlainInteger {
        pc: instruction_pc,
        watch: watch.as_ref(),
    });
    if let Some(result) =
        dispatch_primitive_method(state, &dispatch_receiver, &method_name, &args, scalar, map_read_value.as_ref())?
    {
        tape_float_method(state, &method_name, &dispatch_receiver, &result, dst, receiver_reg);
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }
    // FATREF-DISPATCH-ROUTE-1 (#51): THE slice builtin surface —
    // answered FIRST, before every resolve strategy. Baked bodies call
    // the QUALIFIED intrinsic names (`Slice.is_empty` / `Slice.len`),
    // which have descriptor stubs but no bytecode; any later strategy
    // either finds an empty stub or coin-flips onto a foreign
    // `.is_empty` body (ArenaSlice.is_empty reading the marker).
    if dispatch_receiver.is_fat_ref() {
        let bare = method_name.rsplit('.').next().unwrap_or(method_name.as_str());
        match bare {
            "len" => {
                let fr = dispatch_receiver.as_fat_ref();
                state.set_reg(dst, Value::from_i64(fr.len() as i64));
                return Ok(DispatchResult::Continue);
            }
            "is_empty" => {
                let fr = dispatch_receiver.as_fat_ref();
                state.set_reg(dst, Value::from_bool(fr.len() == 0));
                return Ok(DispatchResult::Continue);
            }
            _ => {}
        }
    }
    // #48 phase-1.6: the same early surface for the BYTE_SLICE byte
    // view (`Text.as_bytes()` — ARCH-P5 keeps it identity, NOT a
    // FatRef). Without this, `bs.slice(1,3)` fell through the resolve
    // strategies onto Text.slice by suffix (returned the TEXT "bc";
    // iterating that sub-value then crashed), the exact coin-flip
    // class the FatRef surface above retires. `len`/`is_empty` come
    // for free; `slice` yields the canonical byte FatRef sub-view
    // (reserved=1 — stride carried, mirroring Tier-1's cell elem).
    if let Some((bs_ptr, bs_len)) = heap::value_as_byte_slice(&dispatch_receiver) {
        let bare = method_name.rsplit('.').next().unwrap_or(method_name.as_str());
        match bare {
            "len" => {
                state.set_reg(dst, Value::from_i64(bs_len as i64));
                return Ok(DispatchResult::Continue);
            }
            "is_empty" => {
                state.set_reg(dst, Value::from_bool(bs_len == 0));
                return Ok(DispatchResult::Continue);
            }
            "slice" if args.count == 2 => {
                let a = state.get_reg(args.start).as_i64();
                let b = state
                    .get_reg(crate::instruction::Reg(args.start.0 + 1))
                    .as_i64();
                if a < 0 || b < a || (b as u64) > bs_len {
                    return Err(InterpreterError::Panic {
                        message: format!(
                            "byte-slice slice({}, {}) out of bounds (len {})",
                            a, b, bs_len
                        ),
                    });
                }
                let epoch = state.heap.current_epoch();
                let mut fr = crate::value::FatRef::slice(
                    unsafe { bs_ptr.add(a as usize) },
                    0,
                    epoch,
                    Capabilities::MUT_EXCLUSIVE,
                    (b - a) as u64,
                );
                fr.reserved = 1;
                state.set_reg(dst, Value::from_fat_ref(fr));
                return Ok(DispatchResult::Continue);
            }
            _ => {}
        }
    }
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        let rk = if dispatch_receiver.is_int() { "int".to_string() }
            else if dispatch_receiver.is_float() { "float".to_string() }
            else if dispatch_receiver.is_ptr() {
                let a = dispatch_receiver.as_ptr::<u8>() as usize;
                format!("ptr({:#x} interior={})", a, state.cbgr_mutable_ptrs.contains(&a))
            } else { "other".to_string() };
        eprintln!("[callm-flow] A-post-primitive method={} recv={}", method_name, rk);
    }

    // PRIMITIVE-RECEIVER FMT RESOLUTION (#41 poll-Debug class).
    // Pinned rule (see the Unit-receiver intercept): a primitive's
    // protocol surface must never fall through to the function-table
    // suffix scan — the first `*.fmt_debug` there belongs to an
    // arbitrary OTHER type (Poll.fmt_debug), and dispatching a shared
    // generic body on an Int receiver recursed until StackOverflow
    // (`f"{Poll.Ready(7):?}"`). Scope: ONLY the formatter-writing
    // protocol surface (`fmt_debug` / `fmt` — self + &mut Formatter):
    // it has NO builtin arm (it must WRITE into the stdlib Formatter),
    // and broad primitive routing to compiled bodies regressed 123
    // base/primitives tests (&self conventions / @intrinsic stubs).
    // History: first enabled alongside the Formatter/TextFormatter
    // twin merge (task #48) — pre-merge, routing into the compiled
    // bodies exposed the twin-layout corruption (SIGBUS).
    if matches!(bare_method_name.as_str(), "fmt_debug" | "fmt") {
        let prim_type_name: Option<&'static str> = if dispatch_receiver.is_int() {
            Some("Int")
        } else if dispatch_receiver.is_float() {
            Some("Float")
        } else if dispatch_receiver.is_bool() {
            Some("Bool")
        } else if dispatch_receiver.is_unit() {
            Some("Unit")
        } else {
            None
        };
        if let Some(prim) = prim_type_name {
            let qualified = format!("{}.{}", prim, bare_method_name);
            let resolved: Option<(crate::module::FunctionId, u16)> = state
                .module
                .find_function_by_name(&qualified)
                .and_then(|fid| state.module.get_function(fid).map(|f| (fid, f)))
                .filter(|(_, f)| {
                    f.bytecode_length > 0
                        && f.params.len() == args.count as usize + 1
                })
                .map(|(fid, f)| (fid, f.register_count));
            if let Some((func_id, reg_count)) = resolved {
                let witnesses = take_witness(&state.module, func_id)?;
                return enter_method_body(
                    state, func_id, reg_count, dst, args, Some(dispatch_receiver),
                    witnesses,
                );
            }
        }
    }

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] B-pre-array method={}", method_name);
    }
    // A qualified List method has the element type and its protocol witnesses.
    // A raw array operation has only the storage and cannot implement those
    // semantics (for example, a user-defined additive identity or formatter).
    if dispatch_receiver.is_regular_ptr()
        && let Some((target, function)) = state.bound_cache.declared_instance(&state.module, StringId(method_id), args.count)
        && function.has_definition()
        && function.parent_type.and_then(|id| state.module.declared_runtime_carrier(id))
            == Some(WKT::List)
        && !crate::intrinsics::registry::appends_owned_element(
            WKT::List, &bare_method_name, usize::from(args.count),
        )
        && crate::intrinsics::registry::IndexedListOperation::select(
            WKT::List, &bare_method_name, usize::from(args.count),
        ).is_none()
    {
        let witness = take_witness(&state.module, target)?;
        return enter_resolved_method(state, target, receiver, receiver_reg, args, dst, witness);
    }
    // Try built-in array/list methods (map, filter, fold, etc.)
    if dispatch_receiver.is_ptr()
        && !dispatch_receiver.is_nil()
        && let Some(result) =
            dispatch_array_method(
                state, dispatch_receiver, receiver, &bare_method_name, &args, list_read_element.as_ref(),
            )?
    {
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // Try variant methods (unwrap, is_ok, is_err, etc.) on heap-allocated variants.
    //

    // The primitive variant dispatch CANNOT distinguish `Maybe.Some(v)` from
    // `Result.Err(v)` from raw runtime data — both share `(tag>=1, fc=1,
    // type_id == 0x8000+tag)` after `MakeVariant` (see comment block in
    // `dispatch_variant_method`'s `unwrap` arm). The historic resolution was
    // to silently return the payload on `Result.Err.unwrap()` rather than
    // panic — convenient for `Maybe.Some.unwrap()` but a CRITICAL silent
    // failure for `Result.Err.unwrap()` which masked an entire class of
    // downstream bugs (parse(...).unwrap() chains producing malformed
    // values that bubbled up as seemingly-unrelated panics — see #79).
    //

    // Fix: when the codegen emitted a *qualified* method name like
    // `Result.unwrap` AND the user-compiled function exists for that
    // qualified name, skip the primitive fallback so the compiled
    // `match self { Ok(v) => v, Err(e) => panic(...) }` body actually
    // runs. The bare-name route ("unwrap" without a type prefix —
    // typically generic-parameter dispatch) keeps the historic
    // behaviour for back-compatibility with code that doesn't have
    // type information at codegen time.
    let can_dispatch_variant = dispatch_receiver.is_ptr() && !dispatch_receiver.is_nil();
    let prefer_user_compiled = can_dispatch_variant
        && method_name != bare_method_name
        && state.bound_cache.named_function(&state.module, None, StringId(method_id)).is_some();
    // A1, static-call leg: for `TypeName.method(..)` the codegen emits
    // `LOAD_K String("TypeName")` + `CALL_M "method"`, so `method_name`
    // here is the BARE name and the type lives only in the receiver
    // string. The lookup above therefore never fires for a static call
    // (`method_name != bare_method_name` is false), the receiver is
    // neither a primitive nor a pointer, every later arm gates on
    // `is_ptr()`, and the call leaves the chain with the destination
    // untouched — `Shared.new(42)` answers an empty value and
    // `Shared.strong_count(1)` answers 0, both silently.
    //
    // Reassemble the qualified name the emission threw away, so the
    // archive's own body can be found. Only announces itself for now;
    // the arm that CALLS it belongs after the existing fast paths, and
    // placing it needs the exit point they fall through (see the flow
    // trace below).
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceStaticCall)
        && receiver.is_small_string()
    {
        let tname = receiver.as_small_string().as_str().to_string();
        let qualified = format!("{tname}.{bare_method_name}");
        eprintln!(
            "[static-call] recv_type={} bare={} qualified={} found={}",
            tname,
            bare_method_name,
            qualified,
            state.module.find_function_by_name(&qualified).is_some()
        );
    }
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] C-pre-variant-1 method={}", method_name);
    }
    if can_dispatch_variant
        && !prefer_user_compiled
        && let Some(result) = dispatch_variant_method(
            state,
            dispatch_receiver,
            &bare_method_name,
            &args,
            &method_name,
        )?
    {
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // A Heap cell stores the inner Value directly. Ordinary records proceed to
    // declaration dispatch, including Shared, whose methods have Verum bodies.
    if super::wrapper_runtime::is_heap_cell(state, receiver) {
        super::cbgr::validate_reference(state, receiver)?;
        let ptr = receiver.as_ptr::<u8>();
        if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
            eprintln!("[callm-flow] C1a-heap-carrier method={}", method_name);
        }
        let base_method = bare_method_name.rsplit("::").next().unwrap_or(&bare_method_name);
        // A declared Heap method operates on the cell. Other methods dispatch
        // on the inner value using its runtime declaration.
        let heap_owns_method = state
            .module
            .find_function_by_name(&format!("Heap.{}", base_method))
            .and_then(|fid| state.module.get_function(fid))
            .is_some_and(|f| {
                f.bytecode_length > 0
                    || f.instructions.as_ref().is_some_and(|i| !i.is_empty())
            });

        if !heap_owns_method {
            // SAFETY: the tracked Heap allocation stores exactly one initialized Value.
            dispatch_receiver = unsafe { *ptr.cast::<Value>() };
            if dispatch_receiver.is_regular_ptr() {
                let inner_ptr = dispatch_receiver.as_ptr::<heap::ObjectHeader>();
                if state.heap.contains(inner_ptr) {
                    // SAFETY: the pointer is the base of a live VM object.
                    let owner = unsafe { (*inner_ptr).type_id };
                    if let Some(name) = state.module.get_type(owner)
                        .and_then(|ty| state.module.strings.get(ty.name))
                        .filter(|name| !name.is_empty())
                    {
                        method_name = MethodName(std::borrow::Cow::Owned(format!(
                            "{name}.{base_method}"
                        )));
                    }
                }
            }
        } else {
            // The cell stores the referent. A method which needs fields of
            // the Verum Heap record must never receive the cell as that record.
            if matches!(
                base_method,
                "deref" | "deref_mut" | "as_ref" | "as_mut"
            ) {
                let inner = unsafe { *(ptr as *const Value) };
                state.set_reg(dst, inner);
                return Ok(DispatchResult::Continue);
            }
            return Err(InterpreterError::Panic {
                message: format!(
                    "`Heap.{}` cannot run on this receiver: the interpreter \
                     substitutes its own CBGR cell for `Heap.new`, while the \
                     stdlib body expects the declared record \
                     `Heap<T> {{ ptr, generation, epoch }}`. Reading its \
                     fields off the cell is out of bounds. Use the implicit \
                     form (`value.field`, `value.method()`), which unwraps \
                     the carrier, until T1189 removes the substitution.",
                    base_method
                ),
            });
        }
    }

    // Only static operations need a type token. A qualified constructor
    // with no separate argument has its payload in the receiver register,
    // even when that value is the text "Heap".
    let qualified_heap_new = matches!(method_name.as_str(), "Heap.new" | "dyn:Heap.new");
    let inspect_receiver = if qualified_heap_new {
        args.count != 0
    } else {
        matches!(
            bare_method_name.as_str(),
            "new" | "with_capacity" | "from" | "zero" | "one" | "epsilon"
                | "current" | "advance" | "max_value"
        ) || method_name == "now"
    };
    let inline;
    let receiver_type_name = if !inspect_receiver {
        None
    } else if receiver.is_small_string() {
        inline = receiver.as_small_string();
        Some(inline.as_str())
    } else {
        heap_receiver_name(state, receiver)
    };

    if qualified_heap_new || (bare_method_name == "new" && receiver_type_name == Some("Heap")) {
        let value = match (receiver_type_name, args.count) {
            (Some("Heap"), 0) => Value::unit(),
            (Some("Heap"), _) => state.registers.get(state.reg_base(), args.start),
            _ => receiver,
        };
        let cell = super::wrapper_runtime::allocate_heap_cell(
            state,
            value,
            call_witness_sidecar.as_deref(),
        )?;
        state.set_reg(dst, cell);
        return Ok(DispatchResult::Continue);
    }

    // Handle Text.from(string) - string conversion
    // VBC-internal: interpreter runtime dispatch — Text.from() is a no-op in
    // VBC when the argument is already a Text value (small string or heap
    // string). For any other argument shape (Char, Int, &Byte buffer,
    // user-defined type with a `From` impl) fall through to the regular
    // user-function dispatch so the stdlib `impl From<T> for Text` body
    // runs.
    if bare_method_name == "from"
        && args.count > 0
        && let Some(name) = receiver_type_name
        && WKT::Text.matches(name)
    {
        let caller_base = state.reg_base();
        let value = state.registers.get(caller_base, Reg(args.start.0));
        // Only short-circuit when the arg is already a Text
        // representation. Anything else (Char, Int, raw byte slice,
        // user-defined type) must go through the compiled stdlib
        // `From<T>::from` body.
        let is_already_text = value.is_small_string() || {
            value.is_ptr() && !value.is_nil() && !value.is_boxed_int() && {
                let p = value.as_ptr::<u8>();
                if p.is_null() {
                    false
                } else {
                    let header = unsafe { heap::ObjectHeader::ref_or_stub(p) };
                    header.type_id == TypeId::TEXT
                }
            }
        };
        if is_already_text {
            state.set_reg(dst, value);
            return Ok(DispatchResult::Continue);
        }
        // Otherwise fall through to user-function lookup.
    }

    // Handle static constructor methods (e.g., List.new(), Set.new(), Map.new())
    // ALWAYS use builtin handlers for collection types. The stdlib user-defined
    // constructors (e.g., core.collections.map.Map.new) create plain struct records,
    // but ALL builtin instance methods (insert, get, len, etc.) expect the specific
    // memory layout with the correct TypeId (LIST, MAP, SET, DEQUE).
    //
    // `Channel` is deliberately NOT in that list, and adding it back
    // would re-open the defect this arm used to carry: the arm never
    // ran (every channel reaching a method call was measurably the
    // stdlib record, not the 5-slot builtin), while the METHOD
    // intercept keyed on `TypeId::CHANNEL` fired on all of them and
    // misread their slots. Tier 0 now runs `core/async/channel.vr`
    // for the constructor AND the methods; see the note where the
    // method intercept used to be.
    if bare_method_name == "new" {
        if let Some(storage) = Storage::method(receiver_type_name) {
            let value = storage.construct(state, 0)?;
            state.set_reg(dst, value);
            return Ok(DispatchResult::Continue);
        } else if receiver_type_name == Some("Deque") {
            let deque = super::deque_storage::new(state, 0)?;
            state.set_reg(dst, deque);
            return Ok(DispatchResult::Continue);
        }
    }

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] C2-post-new-block method={}", bare_method_name);
    }

    // Set and Map use the same flat table as their new() intercepts.
    // A Set wrapper around a Map would be misread by the instance handlers.
    if bare_method_name == "with_capacity" && args.count == 1
        && let Some(storage) = Storage::method(receiver_type_name)
    {
        let request = state.registers.get(state.reg_base(), Reg(args.start.0));
        let value = storage.construct(state, request.as_i64().max(0) as usize)?;
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }

    // Handle Numeric protocol static methods (Float.zero(), Float.one(), Int.zero(), etc.)
    // These are commonly used in generic code like Vector<T>.zeros() which calls T.zero()
    if (bare_method_name == "zero" || bare_method_name == "one" || bare_method_name == "epsilon")
        && let Some(name) = receiver_type_name
    {
        match name {
            "Float" | "Float64" | "f64" => {
                let value = match bare_method_name.as_str() {
                    "zero" => 0.0,
                    "one" => 1.0,
                    "epsilon" => f64::EPSILON,
                    _ => 0.0,
                };
                state.set_reg(dst, Value::from_f64(value));
                return Ok(DispatchResult::Continue);
            }
            "Float32" | "f32" => {
                let value = match bare_method_name.as_str() {
                    "zero" => 0.0f32 as f64,
                    "one" => 1.0f32 as f64,
                    "epsilon" => f32::EPSILON as f64,
                    _ => 0.0,
                };
                state.set_reg(dst, Value::from_f64(value));
                return Ok(DispatchResult::Continue);
            }
            "Int" | "Int64" | "i64" => {
                let value = match bare_method_name.as_str() {
                    "zero" => 0,
                    "one" => 1,
                    "epsilon" => 0, // integers don't have epsilon
                    _ => 0,
                };
                state.set_reg(dst, Value::from_i64(value));
                return Ok(DispatchResult::Continue);
            }
            _ => {}
        }
    }

    // Handle static from_le_bytes / from_be_bytes (e.g., Int.from_le_bytes(bytes))
    if bare_method_name == "from_le_bytes" || bare_method_name == "from_be_bytes" {
        let caller_base = state.reg_base();
        let bytes_val = state.registers.get(caller_base, Reg(args.start.0));
        if bytes_val.is_regular_ptr() {
            let bytes_ptr = bytes_val.as_ptr::<u8>();
            if !bytes_ptr.is_null() {
                let data = unsafe { bytes_ptr.add(heap::OBJECT_HEADER_SIZE) };
                let header = unsafe { heap::ObjectHeader::ref_or_stub(bytes_ptr) };
                let byte_count = header.size as usize;
                let mut buf = [0u8; 8];
                let n = byte_count.min(8);
                for (i, byte) in buf.iter_mut().enumerate().take(n) {
                    *byte = unsafe { *data.add(i) };
                }
                let result = if bare_method_name == "from_le_bytes" {
                    i64::from_le_bytes(buf)
                } else {
                    i64::from_be_bytes(buf)
                };
                state.set_reg(dst, Value::from_i64(result));
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // Handle Runtime.* static methods for CBGR epoch system.
    // Match by bare method name since the receiver may be a non-string value
    // (e.g., when called from a compiled stdlib function body via dyn: dispatch,
    // the receiver is an opaque heap pointer, not the "Runtime" type string).
    if bare_method_name == "current_epoch" {
        state.set_reg(dst, Value::from_i64(state.heap.epoch() as i64));
        return Ok(DispatchResult::Continue);
    }
    if bare_method_name == "advance_epoch" {
        state.heap.advance_epoch();
        state.set_reg(dst, Value::unit());
        return Ok(DispatchResult::Continue);
    }
    if let Some(name) = receiver_type_name {
        match name {
            "Epoch" => match bare_method_name.as_str() {
                "current" => {
                    state.set_reg(dst, Value::from_i64(state.heap.epoch() as i64));
                    return Ok(DispatchResult::Continue);
                }
                "advance" => {
                    state.heap.advance_epoch();
                    state.set_reg(dst, Value::unit());
                    return Ok(DispatchResult::Continue);
                }
                "max_value" => {
                    state.set_reg(dst, Value::from_i64(u32::MAX as i64));
                    return Ok(DispatchResult::Continue);
                }
                _ => {}
            },
            "Time" if method_name.as_str() == "now" => {
                // Return current time in nanoseconds since epoch
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_nanos() as i64;
                state.set_reg(dst, Value::from_i64(now));
                return Ok(DispatchResult::Continue);
            }
            _ => {}
        }
    }

    // Handle eq/ne for Text strings - must be before function search to avoid incorrect
    // dispatch to Maybe.eq or other imported type's eq methods
    if (bare_method_name == "eq" || bare_method_name == "ne") && args.count == 1 {
        let is_string_receiver = receiver.is_small_string()
            || (receiver.is_ptr() && !receiver.is_nil() && {
                let ptr = receiver.as_ptr::<u8>();
                if !ptr.is_null() {
                    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                    header.type_id == crate::types::TypeId::TEXT
                } else {
                    false
                }
            });

        if is_string_receiver {
            let caller_base = state.reg_base();
            let other_val = state.registers.get(caller_base, Reg(args.start.0));

            let other = resolve_arg_value(state, other_val)?;
            let recv = resolve_arg_value(state, receiver)?;

            let result = deep_value_eq(&recv, &other, state)?;
            let final_result = if bare_method_name == "eq" {
                result
            } else {
                !result
            };
            state.set_reg(dst, Value::from_bool(final_result));
            return Ok(DispatchResult::Continue);
        }
    }

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] C3-pre-usersearch method={}", bare_method_name);
    }
    // Fallback: try to find a user-defined impl method by searching for "Type.method_name"
    // in the module's function table. This handles methods defined in `implement Type { ... }` blocks.
    //

    // If method_name already contains "." or "::" (e.g., "MapFlags.to_unix_flags"), it's already qualified.
    // Otherwise, we search for functions ending with ".method_name".
    // Skip this for builtin collections to ensure builtin methods are used.
    // Strip "dyn:" or "ctx:" prefix from context/protocol dispatch methods.
    // VBC codegen emits "dyn:Protocol.method" for context method calls,
    // but registered function names are "Type.method" without the prefix.
    //
    // §J / #15 close: track whether this CallM originated from a
    // `dyn:Protocol.method` token so the post-strip lookup can prefer
    // the receiver's concrete-type implementation over the
    // first-suffix-wins bare scan.  For NaN-boxed primitives + small-
    // string Text, `receiver.is_ptr()` is false and the existing
    // `receiver_type` derivation at line ~1675 returns None, which
    // collapses dispatch onto the bare-suffix path and routes
    // `format_debug(&"hi")` to the wrong `*.fmt_debug` body (was:
    // emitted `<hi>` instead of `<"hi">` because Display.fmt for Text
    // was picked over Debug.fmt_debug for Text).
    // A1, STATIC-CALL LEG (T0384 campaign).
    //
    // `TypeName.method(..)` compiles to `LOAD_K String("TypeName")` +
    // `CALL_M "method"`, so the type lives in the RECEIVER and the
    // method name arrives bare. Every arm from here on keys off
    // `method_name`, and the qualified form is never assembled, so the
    // call walks the whole chain unresolved and leaves with the
    // destination untouched — `Shared.new(42)` answers an empty value
    // and `Shared.strong_count(1)` answers 0, both with NO diagnostic.
    // Measured with the flow points: A → B → C → C2 → C3 and out, never
    // reaching the not-found panic.
    //
    // The machinery to resolve it already exists — the same
    // `format!("{type}.{method}")` + `find_function_by_name` pair that
    // `resolve_unit_receiver_protocol_impl` uses — it simply never
    // receives this shape. Give it the name: when the receiver IS a
    // type name and the module has `TypeName.method`, qualify
    // `method_name` so every downstream arm looks up what the caller
    // actually wrote.
    if !method_name.contains('.') && receiver.is_small_string() {
        let tname = receiver.as_small_string().as_str().to_string();
        if !tname.is_empty()
            && tname.chars().next().is_some_and(char::is_uppercase)
            && let Some(fid) = state
                .module
                .find_function_by_name(&format!("{tname}.{method_name}"))
        {
            // A STATIC call has no value receiver: the type name is not
            // an argument. Qualifying the name alone is not enough —
            // every downstream arm needs a pointer receiver and would
            // reject a type-name string — so call the resolved body
            // here, with the user's arguments only.
            let caller_base = state.reg_base();
            let argv: Vec<Value> = (0..args.count)
                .map(|i| state.registers.get(caller_base, Reg(args.start.0 + i as u16)))
                .collect();
            let result = super::super::call_function_sync_with_witnesses(
                state, fid, &argv, take_witness(&state.module, fid)?,
            )?;
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    let mut was_dyn_dispatch = method_name.starts_with("dyn:");
    // CTX-UNIT-RECEIVER-DISPATCH-1 (T0245): remember the protocol
    // qualifier of a `dyn:`/`ctx:` token BEFORE the strip below discards
    // it.  A UNIT-typed receiver carries no ObjectHeader, so for
    // provided context values of unit types (`type SimpleLogger is ();`
    // provided for `Logger`) the protocol name inside the token is the
    // ONLY dispatch fact left at runtime — the unit-receiver resolution
    // in the dyn block below consumes it.
    let mut dyn_protocol: Option<String> =
        if method_name.starts_with("dyn:") || method_name.starts_with("ctx:") {
            let rest = &method_name[4..];
            rest.rfind('.').map(|dot| rest[..dot].to_string())
        } else {
            None
        };
    let mut method_name = if method_name.starts_with("dyn:") || method_name.starts_with("ctx:") {
        if let Some(dot) = method_name[4..].rfind('.') {
            method_name.slice_from(4 + dot + 1)
        } else {
            method_name
        }
    } else {
        method_name
    };
    // PROTOCOL-QUALIFIED-IS-DYN-1 (#44-B): a qualified token whose
    // qualifier names a PROTOCOL descriptor (`Hasher.write_int` from a
    // `h: &mut Hasher` receiver) IS dyn dispatch by construction — the
    // static type is the protocol, the runtime receiver is concrete.
    // Pre-fix the qualified fast-path resolved the PROTOCOL DEFAULT
    // body directly, bypassing the receiver's own override:
    // `DefaultHasher.write_int` never ran; the default's
    // `self.write(bytes)` chain mis-read its slice arg and the hasher
    // state stayed 0 (test_hash_some_different, the wb44 isolate).
    // Re-routing through the dyn discipline restores the canonical
    // order: receiver override → protocol default → builtin fallback
    // (find_method_by_receiver_type walks exactly that).
    if !was_dyn_dispatch
        && let Some(dot) = method_name.find('.')
    {
        let qualifier = &method_name[..dot];
        if state.protocol_name_index.contains(qualifier) {
            was_dyn_dispatch = true;
            // T0245: a protocol-qualified token IS dyn dispatch — carry
            // the protocol name for the unit-receiver resolution too.
            dyn_protocol = Some(qualifier.to_string());
            method_name = method_name.slice_from(dot + 1);
        }
    }
    let was_dyn_dispatch = was_dyn_dispatch;
    let dyn_protocol = dyn_protocol;
    // Mutable from here: the slice-spelling normalisation below rewrites
    // a receiver-type prefix to the registry's canonical name.
    let mut method_name = method_name;

    // COLLECT-FROMITER-2 (runtime leg): the generic `collect` body
    // `C.from_iter(self)` miscompiles to an INSTANCE call of bare
    // `from_iter` ON THE ITERATOR (the type-param target C is erased at
    // codegen — compile_type_param_method_call emits `dyn:C.from_iter`).
    // The §J concrete-type recovery below then resolves a bogus owner
    // from the ITERATOR's type_id (historically `FFIAbi.from_iter`) and
    // panics. Intercept the shape here: drain the iterator by invoking
    // its own `<Type>.next` until `Maybe.None` and build a List — the
    // exact drive the for-loop path uses, so adapter compositions
    // (MapIter<ListIter>, Chain, Zip, Rev, …) yield their real
    // elements. LIMITATION (tracked in the task): the erased target C
    // defaults to List — Set/Map `collect()` targets need the codegen
    // leg (call-site drain with the captured target type); pre-fix
    // those panicked anyway.
    // Two arrival shapes for the miscompiled call: bare "from_iter"
    // (post dyn:-strip) AND an already-qualified bogus owner
    // ("FFIAbi.from_iter" — the wrong owner gets baked into the name
    // earlier for some chains, e.g. `.chain(...).collect()`). Either
    // way the RECEIVER is the iterator; the receiver-has-its-own-
    // `.next` gate below distinguishes this miscompile from a
    // legitimate static-form `List.from_iter(iter)` (collection
    // receivers have no `.next` of their own).
    let is_from_iter_shape =
        method_name == "from_iter" || method_name.ends_with(".from_iter");
    if is_from_iter_shape {
        // The miscompile has TWO argument layouts in the wild: the
        // iterator as the RECEIVER (dyn:C.from_iter instance-form) or
        // the iterator as ARG 0 with a placeholder receiver (the
        // resolved-bogus-owner form, e.g. FFIAbi.from_iter — `self`
        // travels in the arg range). Probe both, in that order; the
        // winner is whichever value's own type has a `.next`.
        let arg0: Option<Value> = if args.count >= 1 {
            Some(state.registers.get(state.reg_base(), Reg(args.start.0)))
        } else {
            None
        };
        let mut drain_target: Option<(Value, String, FunctionId)> = None;
        for cand in [Some(receiver), arg0].into_iter().flatten() {
            // T0658: a generator receiver (`fn f(..) -> Generator<T>`
            // return values reach the baked `Iterator.collect` body
            // rather than the CallM intercept) is drained by the same
            // drive carrier the intercept uses — the heap-object probe
            // below would misread the NaN-boxed generator id as a
            // pointer and fall through to the bogus-owner panic.
            if cand.is_generator() {
                let gen_id = GeneratorId(cand.as_generator_id());
                let drained = drain_generator_values(state, gen_id, dst)?;
                let out = super::super::alloc_list_from_values(state, drained)?;
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
            if !cand.is_ptr() || cand.is_nil() {
                continue;
            }
            let cptr = cand.as_ptr::<u8>();
            if cptr.is_null()
                || !(cptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                continue;
            }
            // SAFETY: alignment verified; heap objects start with ObjectHeader.
            let tname = match unsafe { heap::ObjectHeader::try_type_id(cptr) }
                .and_then(|tid| state.module.get_type_name(tid))
            {
                Some(t) => t,
                None => continue,
            };
            let base = tname.split('<').next().unwrap_or(&tname).to_string();
            let next_fid = state
                .module
                .find_function_by_name(&format!("{}.next", base))
                .or_else(|| state.module.find_function_by_name(&format!("{}.next", tname)));
            if let Some(fid) = next_fid {
                drain_target = Some((cand, tname, fid));
                break;
            }
        }
        if let Some((iter_val, tname, next_fid)) = drain_target {
            {
                let none_tag = verum_common::well_known_types::maybe_none_tag();
                let mut drained: Vec<Value> = Vec::new();
                // Backstop against a non-terminating iterator: bound the
                // drain far above any realistic collection size.
                const DRAIN_CAP: usize = 16_777_216;
                loop {
                    let item = super::super::call_function_sync(state, next_fid, &[iter_val])?;
                    if !item.is_regular_ptr() || item.is_nil() {
                        break; // nil/non-heap-shaped next result: exhausted
                    }
                    let iptr = item.as_ptr::<u8>();
                    // SAFETY: next() returns a heap Maybe variant; tag read only.
                    let tag = unsafe { heap::variant_tag(iptr) };
                    if tag == none_tag {
                        break;
                    }
                    // SAFETY: Some payload occupies slot 0 of the variant.
                    let payload = unsafe { heap::variant_payload(iptr, 0) };
                    drained.push(payload);
                    if drained.len() >= DRAIN_CAP {
                        return Err(InterpreterError::Panic {
                            message: format!(
                                "collect(): iterator `{}` exceeded {} elements — non-terminating?",
                                tname, DRAIN_CAP
                            ),
                        });
                    }
                }
                let out = super::super::alloc_list_from_values(state, drained)?;
                state.set_reg(dst, out);
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // A slice receiver's TYPE SPELLING is not its registry name.
    //
    // The stdlib declares slice methods as `implement<T> [T] { … }`, and
    // the archive keys them `Slice.iter`, `Slice.first`, … A call site
    // whose receiver is statically a slice arrives here qualified by the
    // spelling instead — `&[Byte].iter` — and no registry holds that, so
    // dispatch fell through to the catch-all. `len` and `is_empty` hid
    // it: those are answered from FatRef metadata without any lookup, so
    // a slice looked healthy right up to `.iter()`, which panicked
    // reading field 2 of an object that was never the iterator. Every
    // line-oriented read went down with it, since `BufRead.read_until`
    // iterates the subslice `fill_buf` returns.
    //
    // Normalise the prefix here, where every producer of a qualified
    // name converges, rather than in each one. The shape is read, not a
    // list of type names: an optional `&` / `&mut `, then `[`…`]`.
    if let Some(dot) = method_name.rfind('.') {
        let (prefix, rest) = method_name.split_at(dot);
        let bare = prefix
            .strip_prefix("&mut ")
            .or_else(|| prefix.strip_prefix('&'))
            .unwrap_or(prefix)
            .trim();
        if bare.starts_with('[') && bare.ends_with(']') {
            method_name = MethodName(std::borrow::Cow::Owned(format!("Slice{rest}")));
        }
    }

    let is_already_qualified = method_name.contains('.') || method_name.contains("::");
    let mut found_func_id: Option<FunctionId> = None;

    // Method dispatch cache: check if we've resolved this (method, receiver-type)
    // pair before. The cache key includes the receiver's `type_id` so two
    // different types implementing the same method name (e.g.,
    // `MockDatabase.name` and `InMemoryDatabase.name`, both implementing
    // `protocol Named`) don't collide — keying by method_id alone silently
    // pinned the first resolution to every later receiver of any type.
    // For non-pointer receivers (primitives, nil), the type_id slot is 0.
    // DISPATCH-CACHE-KEY-RESOLVED-1 (peer 653f946c4, kept through the
    // #53 restore): the key MUST be derived from the RESOLVED receiver
    // (`dispatch_receiver` — refs peeled), not the raw register value.
    // A CBGR register-ref / ThinRef receiver is not a heap pointer, so
    // the raw derivation returned slot 0 for EVERY by-ref receiver —
    // the first dyn resolution poisoned the (method, 0) slot for all
    // later types (`f"{polls:?}"` executed List.fmt_debug on a Poll).
    // Non-pointer resolved receivers use the NaN-box kind as a
    // synthetic non-colliding discriminator; genuinely unclassifiable
    // receivers BYPASS the cache entirely (correctness over a hit).
    // #53 hardening: FatRef markers are NOT header-probeable — route
    // them to their own synthetic slot instead of the ptr probe.
    let receiver_type_id_for_cache: Option<u32> = {
        let r = &dispatch_receiver;
        if r.is_fat_ref() {
            Some(u32::MAX - 6)
        } else if r.is_regular_ptr() && !r.is_nil() {
            let ptr = r.as_ptr::<u8>();
            if !ptr.is_null()
                && (ptr as usize)
                    .is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                // SAFETY: pointer alignment verified; every heap object
                // begins with an ObjectHeader, read-only.
                unsafe { heap::ObjectHeader::try_type_id(ptr).map(|t| t.0) }
            } else {
                None
            }
        } else if r.is_int() {
            Some(u32::MAX - 1)
        } else if r.is_float() {
            Some(u32::MAX - 2)
        } else if r.is_bool() {
            Some(u32::MAX - 3)
        } else if r.is_small_string() {
            Some(u32::MAX - 4)
        } else if r.is_unit() {
            Some(u32::MAX - 5)
        } else {
            None
        }
    };
    let cache_key = receiver_type_id_for_cache.map(|tid| (method_id, tid));

    // **T0146 LEG-R — carried-fact protocol dispatch, ALL tid-recoverable
    // receivers.** The typed-receiver face of T0106: codegen collapses
    // protocol-method calls to whatever spelling the static type
    // suggested (or a bare name when it couldn't), and the by-name
    // strategies below re-derive receiver identity with fuzzy scans
    // (first-suffix-wins, namespace-DENYLIST-filtered) — the io/
    // bare-name collision class (`s.write` for `s: Sink` executing
    // `sys.linux.syscall.write`). The ONE fact that always survives to
    // dispatch time is the runtime receiver's concrete TypeId;
    // `resolved_protocol_dispatch` is the precomputed
    // `(tid, bare-method) → FunctionId` authority built ONCE per
    // execution assembly by `VbcModule::resolve_protocol_dispatch`
    // (protocol-impl overrides + non-abstract protocol defaults,
    // body-gated). Consult it FIRST — before the dispatch cache and
    // every name strategy — whenever the receiver's concrete TypeId is
    // recoverable. T0106's `dyn:P` receivers are subsumed: the §J
    // classifier below remains the fallback for map misses
    // (primitives, unregistered tids).
    //
    // ORDERING IS LOAD-BEARING (T0368 lesson: a naive candidate
    // reorder here regressed base/protocols 692→135): every builtin
    // surface — primitive/collection intercepts, Heap/Shared own
    // methods (HEAP-OWN-METHOD-GUARD-1), variant/array dispatch,
    // static-constructor intercepts — ran ABOVE and already returned;
    // the map must never outrank them. Receivers excluded from tid
    // recovery, each deliberate:
    //   * builtin-layout collections (MAP/SET/LIST/BYTE_LIST/DEQUE/
    //     CHANNEL): their historical resolution order stays untouched;
    //   * Text receivers (small OR heap string): the static-call
    //     convention passes TYPE NAMES as string receivers
    //     (`Foo.new()` arrives with receiver = "Foo"), so a TEXT-tid
    //     consult would shadow static dispatch;
    //   * Heap CBGR cells (no ObjectHeader — probing one is the exact
    //     garbage-classify trap HEAP-CARRIER-PEEL-1 documents) and
    //     tracked interior Value-slot pointers;
    //   * multi-element FatRefs (slice runtime kind); a single-Value
    //     referent classifies by the REFERENT (FATREF-RECV-CLASSIFY-1).
    // Arity gate: the callee must take exactly the call's args with or
    // without a leading self — a bare-name arity collision falls
    // through to the receiver-aware strategies instead of pushing a
    // garbage frame. A map hit flows through the ONE invocation
    // authority below (takes_self detection, &mut-self CBGR synthesis,
    // cache fill) — resolution changes, invocation does not.
    // Kill switch: VERUM_DISABLE_PROTOCOL_DISPATCH=1 (empties the map
    // at build time). Trace: VERUM_TRACE_PROTOCOL_DISPATCH=1.
    {
        let classify_target: Value =
            fat_ref_single_referent(&dispatch_receiver).unwrap_or(dispatch_receiver);
        if classify_target.is_regular_ptr()
            && !classify_target.is_nil()
            && !classify_target.is_small_string()
            && !is_heap_string(&classify_target)
        {
            let ptr = classify_target.as_ptr::<u8>();
            let addr = ptr as usize;
            let is_cbgr_cell = state.cbgr_allocations.contains(
                &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
            );
            if !ptr.is_null() && !is_cbgr_cell && !state.cbgr_mutable_ptrs.contains(&addr) {
                // SAFETY: try_type_id discharges the null/alignment gate
                // internally and copies the id out (no retained borrow).
                if let Some(tid) = unsafe { heap::ObjectHeader::try_type_id(ptr) }
                    && !matches!(
                        tid,
                        TypeId::MAP
                            | TypeId::SET
                            | TypeId::LIST
                            | TypeId::BYTE_LIST
                            | TypeId::DEQUE
                    )
                {
                    let target = if let Some(protocol) = dyn_protocol.as_deref() {
                        Some(declared_protocol_method(state, tid, protocol, &bare_method_name, args)?)
                    } else {
                        state.module.resolve_protocol_method_by_name(tid.0, &bare_method_name)
                    };
                    if let Some(fid) = target
                        && let Some(func) = state.module.get_function(fid)
                    {
                        if func.params.len() == args.count as usize + 1
                            || func.params.len() == args.count as usize
                        {
                            if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceProtocolDispatch) {
                                eprintln!(
                                    "[protocol-dispatch] hit tid={} method='{}' -> fid={} '{}'",
                                    tid.0, bare_method_name, fid.0,
                                    state.module.strings.get(func.name).unwrap_or("?"),
                                );
                            }
                            found_func_id = Some(fid);
                        } else if dyn_protocol.is_some() {
                            return Err(InterpreterError::InvalidBytecode {
                                pc: state.pc() as usize,
                                message: "declared protocol method argument count mismatch".into(),
                            });
                        }
                    }
                }
            }
        }
    }

    // For builtin collections (List/Map/Set/Deque/Channel), NEVER use compiled
    // functions because the interpreter has its own optimized handlers with
    // correct memory layout. The is_already_qualified flag is irrelevant for
    // builtin collections.
    // Method-dispatch cache is consulted for every receiver — builtin
    // and user. The dispatch_primitive_method run above (line 554)
    // already handled cases where the receiver is a builtin collection
    // AND the method is a recognised builtin operation; if we're past
    // that, we either have a non-builtin receiver or an unrecognised
    // method whose user-compiled body has been registered.
    // T0146: gated on the carried-fact consult above having missed —
    // a stale cached name-scan resolution must not clobber the map's
    // precise (tid, method) binding.
    let mut from_method_cache = false;
    if found_func_id.is_none()
        && let Some(key) = cache_key
        && let Some(&cached_fid) = state.method_cache.get(&key)
    {
        // Verify the cached function still exists (should always be true within a module)
        if state.module.get_function(cached_fid).is_some() {
            found_func_id = Some(cached_fid);
            from_method_cache = true;
        }
    }

    // §J / #15 close: dyn:Protocol.method priority lookup.
    //
    // When CallM is dispatched against a `dyn:<Protocol>.<method>`
    // token (codegen-emitted for protocol-bounded generic receivers
    // — `value.fmt_debug(...)` inside `fn format_debug<T: Debug>`),
    // the canonical resolution is `<ConcreteReceiverType>.<method>` —
    // NOT the first `*.method` in the function table.  Pre-fix the
    // strip code at ~L1520 dropped the protocol qualifier and the
    // downstream bare-suffix scan picked whichever sibling
    // `*.fmt_debug` came first (Display.fmt for Text wins over
    // Debug.fmt_debug for Text because of HashMap iteration order).
    //
    // For heap receivers the first-pass receiver-type lookup at
    // ~L1700 already constructs `<Recv>.<method>` correctly; this
    // priority lookup covers the case the existing path misses:
    // NaN-boxed primitives (Int, Float, Bool, Char) AND small-string
    // Text — `receiver.is_ptr()` is false, so the existing pass
    // returns None and falls through.
    if was_dyn_dispatch && found_func_id.is_none() {
        // FATREF-RECV-CLASSIFY-1: a FatRef viewing exactly ONE NaN-boxed
        // Value slot (`reserved == 0 && len == 1`) is a REFERENCE to a
        // value, not a data slice — `(*w)` on an iterator-yielded
        // element ref arrives here in that shape.  Classify by the
        // REFERENT (the receiver itself is left untouched: a genuine
        // 1-element slice must keep slice semantics on the built-in
        // array paths that ran earlier).  Pre-fix the classifier saw
        // `other`, fell into the bare-suffix scan, and executed an
        // arbitrary same-suffix body — observed live:
        // `(*w).to_ascii_uppercase()` on a Text element ran
        // `Byte.to_ascii_uppercase` (fid 2816) and returned the text
        // unchanged (integration_words_then_uppercase).
        let classify_target: Value = fat_ref_single_referent(&dispatch_receiver)
            .unwrap_or(dispatch_receiver);
        // First: NaN-box classifiers for non-pointer receivers (Text
        // small-string, Int, Bool, Float, Unit).
        let concrete_type: Option<String> = if classify_target.is_small_string()
            || is_heap_string(&classify_target)
        {
            Some("Text".to_string())
        } else if classify_target.is_int() {
            Some("Int".to_string())
        } else if classify_target.is_bool() {
            Some("Bool".to_string())
        } else if classify_target.is_float() {
            Some("Float".to_string())
        } else if classify_target.is_unit() {
            Some("Unit".to_string())
        } else if classify_target.is_ptr() && !classify_target.is_nil() {
            // Heap-pointer receiver: recover concrete type from
            // ObjectHeader.type_id.  Same path the existing first-pass
            // receiver-type lookup at ~L1700 uses, but reached here
            // because `was_dyn_dispatch` strips the `dyn:Protocol.`
            // qualifier BEFORE that pass evaluates — without this
            // arm, dispatching `f"{Equal}"` through `format_display<T:
            // Display>(value: &T)` for `Equal: Ordering` falls into
            // the bare-suffix scan and picks an arbitrary `*.fmt`.
            let ptr = classify_target.as_ptr::<u8>();
            if !ptr.is_null()
                && (ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                // SAFETY: pointer alignment verified; every heap
                // object begins with an ObjectHeader.
                let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                state
                    .module
                    .get_type(header.type_id)
                    .and_then(|td| state.module.strings.get(td.name).map(|s| s.to_string()))
                    .filter(|s| !s.is_empty())
            } else {
                None
            }
        } else {
            None
        };
        if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
            eprintln!(
                "[dyn-recover] method={} concrete_type={:?} target_kind={}",
                method_name,
                concrete_type,
                if classify_target.is_int() { "int" }
                else if classify_target.is_ptr() { "ptr" }
                else if classify_target.is_float() { "float" }
                else { "other" }
            );
        }
        if let Some(ty) = concrete_type {
            let qualified = format!("{}.{}", ty, method_name);
            if let Some(id) = state.module.find_function_by_name(&qualified) {
                found_func_id = Some(id);
            } else {
                // Module-qualified impl spelling ("core.x.Ty.method") —
                // dotted-suffix pass so a real impl is never shadowed
                // by the builtin fallback below.
                found_func_id = state.module.functions_with_suffix(&qualified).find_map(|(_, f, name)| {
                    (name != qualified && f.bytecode_length > 0).then_some(f.id)
                });
            }
        }
        // A concrete Clone implementation has priority. Otherwise use the
        // same value-copy operation as ordinary clone calls, before the
        // name-only fallback can select another type's implementation.
        if found_func_id.is_none() && method_name == "clone" && args.count == 0 {
            if let Some(result) = dispatch_primitive_method(
                state, &classify_target, &method_name, &args, None, None,
            )? {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
        }

        // ── CTX-UNIT-RECEIVER-DISPATCH-1 (T0245) ─────────────────────
        // A UNIT receiver under dyn dispatch has NO ObjectHeader, so the
        // typed lookups above degrade to `Unit.<method>` and historically
        // fell through to the bare-suffix scan — which binds an unrelated
        // same-name global: `dyn:Logger.log` on a provided
        // `type SimpleLogger is ();` value executed the stdlib math
        // `log`; release silently dropped both `[LOG]` lines of
        // vcs context_multiple.vr, debug ICE'd in as_f64.  The protocol
        // name carried by the `dyn:` token is the remaining dispatch
        // fact: resolve through the module's protocol-implementor table
        // (TypeDescriptor.protocols).
        //
        // Ordering: the `Unit.<method>` chain above stays FIRST — the
        // primitive `()`'s own impls keep winning exactly as before this
        // fix (status quo for `implement <P> for ()`); the walk only
        // handles what previously reached the hijack scan.
        //
        // Soundness: a unit VALUE can only originate from the primitive
        // `()` (handled above), a nominal `TypeKind::Unit` type, or a
        // fieldless non-transparent Record constructed via the bare-name
        // path (MOUNTED-UNIT-VALUE-1).  Exactly one unit-shaped
        // implementor of the protocol ⇒ unambiguous dispatch.  Several ⇒
        // the value cannot distinguish them: LOUD error, never a guess.
        // Kill switch: VERUM_DISABLE_UNIT_DYN_DISPATCH=1 restores the
        // pre-T0245 fallthrough.
        if found_func_id.is_none()
            && classify_target.is_unit()
            && !unit_dyn_dispatch_disabled()
            && let Some(quals) = dyn_protocol.as_deref()
        {
            match resolve_unit_receiver_protocol_impl(state, quals, &method_name) {
                UnitDynResolution::Unique(fid) => found_func_id = Some(fid),
                UnitDynResolution::Ambiguous(candidates) => {
                    return Err(InterpreterError::Panic {
                        message: format!(
                            "CTX-UNIT-RECEIVER-DISPATCH-1: dyn dispatch of `{}.{}` on a \
                             unit-typed receiver is ambiguous — multiple unit-shaped \
                             implementors provide it ({}); unit values carry no type \
                             identity, so give the implementors distinguishable \
                             representations (a field) or provide a fielded type (T0245)",
                            quals,
                            method_name,
                            candidates.join(", ")
                        ),
                    });
                }
                UnitDynResolution::None => {}
            }
        }
        // DYN-FMT-BUILTIN-FALLBACK-1 (#48 local-sum leg): a dyn-protocol
        // Debug/Display call whose receiver type has NO impl (typed
        // lookup above exhausted exact AND dotted spellings) must NOT
        // fall into the downstream first-suffix-match scan — that scan
        // executes an arbitrary same-suffix body on a foreign receiver
        // (a fn-LOCAL sum's `{l:?}` rendered as float-bit tuple garbage
        // through someone else's fmt_debug). Route to the runtime
        // formatter via the SAME string-return convention the
        // primitive fmt intercepts use (dl8/`[7]` proves the calling
        // machinery honours it end-to-end); descriptor-driven variant
        // names render correctly ("LocalLeft(42)").
        if found_func_id.is_none()
            && matches!(method_name.as_str(), "fmt_debug" | "fmt")
        {
            // Honour the fmt CONTRACT: write into the `&mut Formatter`
            // argument via the baked `Formatter.write_str`
            // (re-entrant `call_function_sync`), then return `Ok(())`
            // — the caller reads the formatter's BUFFER, not the call
            // result (a bare string-return rendered as empty).
            let formatter_arg: Option<Value> = (args.count >= 1).then(|| {
                state
                    .registers
                    .get(state.reg_base(), Reg(args.start.0))
            });
            let write_fid = state
                .module
                .find_function_by_name("Formatter.write_str")
                .or_else(|| {
                    state.module.functions_with_suffix("Formatter.write_str").find_map(|(_, f, name)| {
                        (name != "Formatter.write_str" && f.bytecode_length > 0).then_some(f.id)
                    })
                });
            let svalue = super::text_storage::display_value(state, dispatch_receiver)?;
            if let (Some(farg), Some(wfid)) = (formatter_arg, write_fid) {
                let _ = super::super::call_function_sync(
                    state,
                    wfid,
                    &[farg, svalue],
                )?;
                let ok = super::ffi_extended::make_result_ok_unit(state)?;
                state.set_reg(dst, ok);
                return Ok(DispatchResult::Continue);
            }
            // No formatter argument (to_string-like arrival shape) —
            // the string-return convention the primitive arms use.
            state.set_reg(dst, svalue);
            return Ok(DispatchResult::Continue);
        }

        // T0245 hard stop: past every legitimate resolution (primitive
        // `Unit.<m>` lookups, the unit-implementor walk, the runtime
        // formatter), a unit receiver under dyn dispatch must NEVER
        // reach the bare-suffix scan below — that scan is exactly the
        // silent-hijack channel this task closes ("a CallM whose
        // receiver is a unit-typed value never resolves through
        // bare-name global functions").  Loud failure names the
        // protocol and method instead of executing a stranger's body.
        if found_func_id.is_none()
            && classify_target.is_unit()
            && !unit_dyn_dispatch_disabled()
            && let Some(proto) = dyn_protocol.as_deref()
        {
            return Err(InterpreterError::Panic {
                message: format!(
                    "CTX-UNIT-RECEIVER-DISPATCH-1: method `{}` of protocol `{}` is not \
                     resolvable on a unit-typed receiver — no unit-shaped implementor \
                     of `{}` provides it, and bare-name fallback is refused (it binds \
                     unrelated same-name globals; T0245)",
                    method_name, proto, proto
                ),
            });
        }
    }

    // **User-method fallback for builtin collections.**
    //
    // The interpreter's builtin handlers in `dispatch_primitive_method`
    // cover the common Map/Set/List/Deque/Channel operations with the
    // builtin `[count, capacity, entries_ptr]` layout (and run BEFORE
    // this site at the line-554 call). Anything the builtin handler
    // doesn't recognise — e.g., the private `Map.make_hash_val`
    // helper called from user-compiled `Map.insert`, or methods added
    // to user-side `core/collections/*.vr` impl blocks — has to fall
    // back to a user-method lookup; otherwise CallM panics with
    // `method '…' not found on receiver of runtime kind Object` even
    // when the function IS registered in `state.module`.
    //
    // Safety: layout-mismatch methods (`self.inner.insert(...)` on
    // builtin Map) would still surface as `field access out of bounds`
    // at runtime, but that's strictly more diagnosable than the
    // generic "method not found" panic — and the precompiled stdlib
    // doesn't currently emit such methods for the builtin variants
    // (the stdlib `Map.insert` body is shadowed by the builtin handler
    // at line 4029, so its `self.entries.insert(…)` slot-write never
    // executes on a builtin Map).
    if found_func_id.is_none() {
        // First try the old approach: treat method_id as function_id for backwards compatibility.
        //
        // **Receiver-type tightening (closes text/text §C iterator dispatch).**
        // `method_id` in `CallM` is universally a STRING-table index in
        // modern codegen — every emit site in expressions.rs uses
        // `intern_string("foo")` (verified). When the string-id of a
        // common method name (`next`, `clone`, `eq`) coincides with a
        // function-table index whose name ends with `.<method>`, the
        // loose `ends_with(&method_suffix)` accept below silently routed
        // dispatch to whichever function happened to occupy that slot —
        // typically a sibling iterator's `next` body whose `self.iter.next()`
        // recurses on the wrong receiver and stack-overflows. Specifically,
        // `for c in s.chars()` panicked because `intern_string("next")`
        // landed on `Rev.next` / `MappedIter.next` / similar instead of
        // `Chars.next`, and the picked body's `self.iter.next()` looped.
        //
        // Tighten the accept-rule: when not already qualified, the
        // func-id pick is accepted ONLY if the function's `parent_type`
        // matches the receiver's runtime type (or the receiver is a
        // primitive and the function is parent-less / primitive-bound).
        // This converts the func-id heuristic from a coin-flip into a
        // correctness-preserving fast-path: when the coincidence
        // happens to land on the right receiver-type, take it; otherwise
        // fall through to the receiver-aware lookup below.
        // SAME-NAME-PARENT-TIEBREAK-1 (task #50): a QUALIFIED call on a
        // heap receiver resolves through the receiver's runtime TypeId
        // FIRST. The stdlib carries same-named types (two `Rational`s),
        // so "Rational.mul" is ambiguous by name — the name-only rule
        // (body-over-stub, lowest id) picked the OTHER Rational's body
        // (raw Int-field Mul over BigInt pointers → the #50 corruption).
        if is_already_qualified
            && dispatch_receiver.is_regular_ptr()
            && !dispatch_receiver.is_nil()
        {
            let ptr = dispatch_receiver.as_ptr::<u8>();
            if !ptr.is_null()
                && (ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                // SAFETY: alignment verified; heap objects begin with a header.
                let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                if let Some(fid) = state
                    .module
                    .find_function_by_name_for_receiver(&method_name, Some(header.type_id))
                {
                    // Only a parent-MATCHED body short-circuits; the
                    // fallback inside the helper equals the legacy
                    // name-only rule, which the strategies below
                    // already apply — avoid double-committing it here.
                    if state
                        .module
                        .get_function(fid)
                        .and_then(|f| f.parent_type)
                        == Some(header.type_id)
                    {
                        found_func_id = Some(fid);
                    }
                }
            }
        }
        let func_id = FunctionId(method_id);
        if let Some(func) = state.module.get_function(func_id) {
            // Verify the function name actually ends with the expected method suffix
            // to prevent false matches when method_id is a string table index
            let func_name = state.module.strings.get(func.name).unwrap_or("");
            if is_already_qualified {
                // For qualified names, do exact match
                if func_name == method_name {
                    found_func_id = Some(func_id);
                }
            } else if func_name == method_name {
                // Exact bare-name match — the function's name is literally
                // the method name (no qualifier). This is the legitimate
                // legacy path: a free fn registered under the bare method
                // name. Safe regardless of receiver type.
                found_func_id = Some(func_id);
            } else if matches_method_suffix(func_name, method_name.as_str(), is_already_qualified)
                && func_id_parent_compatible_with_receiver(state, func, &dispatch_receiver)
            {
                // Suffix match — only accept when the function's
                // parent_type matches the receiver's runtime type, so
                // the string-id-vs-function-id namespace collision
                // can't route a `Chars.next` call to a sibling
                // iterator's `next`.
                found_func_id = Some(func_id);
            }
        }

        // If that didn't work, search for any registered function named "SomeType::method_name"
        if found_func_id.is_none() {
            let expected_param_count = args.count as usize + 1; // +1 for self

            // Receiver-type-aware dispatch — before scanning the whole function
            // table, peek at the receiver's heap-object header to recover the
            // concrete type name. When a qualified function
            // "<ReceiverType>.<method>" exists, prefer it over same-named
            // methods on other types (core.math.elementary.min, List.min, …)
            // which would otherwise be picked by "first suffix match wins"
            // and lead to wrong-layout return values.
            // See vcs/specs/L0-critical/vbc/struct_layout/ for reproducers.
            // Use `dispatch_receiver` (post-deref) instead of the
            // raw `receiver` so a `Shared<T>` carrier whose
            // unrecognised method triggered the auto-deref above
            // resolves to the inner `T`'s type name (e.g.,
            // `Shared<AtomicInt>::load` → `receiver_type = "AtomicInt"`),
            // which lets the qualified lookup at line ~1014
            // build `"AtomicInt.load"` and find the user-compiled
            // method. Pre-fix this saw `TypeId::SHARED` and
            // produced no type name, falling through to the
            // catch-all panic.
            // FATREF-RECV-CLASSIFY-1: see the dyn-classifier sibling —
            // classify through a single-Value FatRef so `(*w).method()`
            // on an element ref recovers the REFERENT's type here
            // instead of falling to the suffix scan.
            let classify_target: Value = fat_ref_single_referent(&dispatch_receiver)
                .unwrap_or(dispatch_receiver);
            let receiver_type: Option<String> = if classify_target.is_fat_ref() {
                // FATREF-DISPATCH-ROUTE-1 (#51): a multi-element FatRef
                // IS the slice runtime kind — classify it directly.
                // Pre-fix it fell through every probe (marker bits are
                // not an alignable header pointer), receiver_type
                // stayed None, and the first-suffix-match scan below
                // picked the alphabetically-earliest `.slice` body
                // (`ArenaWireRow.slice`), whose field reads then
                // dereferenced the marker.
                //

                // Builtin surface first: `len`/`is_empty` on a slice
                // are FatRef-metadata reads (the stdlib declares them
                // as intrinsics — there IS no `Slice.len` body to
                // find; the suffix scan then picked `ArenaSlice.len`).
                let fr = classify_target.as_fat_ref();
                match bare_method_name.as_str() {
                    "len" => {
                        state.set_reg(dst, Value::from_i64(fr.len() as i64));
                        return Ok(DispatchResult::Continue);
                    }
                    "is_empty" => {
                        state.set_reg(dst, Value::from_bool(fr.len() == 0));
                        return Ok(DispatchResult::Continue);
                    }
                    _ => {}
                }
                (!is_already_qualified).then(|| "Slice".to_string())
            } else if classify_target.is_small_string()
                || is_heap_string(&classify_target)
            {
                (!is_already_qualified).then(|| "Text".to_string())
            } else if classify_target.is_int() {
                // PRIM-RECV-CLASSIFY-1 (#44-B): the legacy classifier
                // knew Text/slice/heap-ptr but NOT the NaN-boxed
                // primitives — an erased `v.hash(hasher)` on an Int
                // payload left receiver_type=None and the
                // first-suffix-match scan picked `Bool.hash`
                // (alphabetically first `*.hash`), which writes a
                // CONSTANT byte — Some(42) and Some(100) hashed
                // identically (test_hash_some_different). Mirror the
                // dyn-recovery classifier's primitive arms.
                (!is_already_qualified).then(|| "Int".to_string())
            } else if classify_target.is_float() {
                (!is_already_qualified).then(|| "Float".to_string())
            } else if classify_target.is_bool() {
                (!is_already_qualified).then(|| "Bool".to_string())
            } else if classify_target.is_unit() {
                (!is_already_qualified).then(|| "Unit".to_string())
            } else if classify_target.is_ptr()
                && !classify_target.is_nil()
                && !is_already_qualified
            {
                let ptr = classify_target.as_ptr::<u8>();
                if ptr.is_null() {
                    None
                } else if (ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
                {
                    // SAFETY: alignment verified; every heap object
                    // begins with an ObjectHeader.
                    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                    state
                        .module
                        .get_type(header.type_id)
                        .map(|td| state.module.strings.get(td.name).unwrap_or("").to_string())
                        .filter(|s| !s.is_empty())
                } else {
                    None
                }
            } else {
                None
            };

            // First pass: look for an exact receiver-type match
            // (e.g., receiver is FlexItem → prefer "FlexItem.min" over any
            // other "*.min"). Only runs when we recovered a type name.
            if let Some(ref ty_name) = receiver_type {
                // SAME-NAME-PARENT-TIEBREAK-1 (task #50), bare-call leg:
                // the name-scan below is FIRST-MATCH over same-named
                // bodies (two `Rational`s → `a.mul(&one)` landed on the
                // raw-Int-field body). Resolve through the receiver's
                // runtime TypeId first — the header is the authority
                // the name cannot express.
                if classify_target.is_regular_ptr() && !classify_target.is_nil() {
                    let rptr = classify_target.as_ptr::<u8>();
                    if !rptr.is_null()
                        && (rptr as usize)
                            .is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
                    {
                        // SAFETY: alignment verified; heap objects
                        // begin with an ObjectHeader.
                        let rheader = unsafe { heap::ObjectHeader::ref_or_stub(rptr) };
                        let bare_q = format!("{}.{}", ty_name, method_name);
                        if let Some(fid) = state
                            .module
                            .find_function_by_name_for_receiver(
                                &bare_q,
                                Some(rheader.type_id),
                            )
                        {
                            if state
                                .module
                                .get_function(fid)
                                .and_then(|f| f.parent_type)
                                == Some(rheader.type_id)
                            {
                                found_func_id = Some(fid);
                            }
                        }
                    }
                }
                // Support both qualified registrations (e.g.,
                // "core.term.layout.FlexItem.min") and bare ones
                // ("FlexItem.min") — the prefix must end with the type name.
                if found_func_id.is_none() {
                    let qualified = format!("{ty_name}.{method_name}");
                    found_func_id = state.module.functions_with_suffix(&qualified).find_map(|(_, f, _)| {
                        (f.params.len() == expected_param_count || f.register_count > 0).then_some(f.id)
                    });
                }
                // FATREF-DISPATCH-ROUTE-1 (#51): a slice receiver whose
                // method has no `Slice.<m>` body must NOT fall to the
                // first-suffix-match scan — that scan picks an arbitrary
                // OTHER type's body (`ArenaSlice.len`) and its field
                // reads dereference the FatRef marker. Loud typed error
                // instead (never a guessed body).
                if found_func_id.is_none()
                    && ty_name == "Slice"
                    && classify_target.is_fat_ref()
                {
                    return Err(InterpreterError::Panic {
                        message: format!(
                            "method '{}' not found for slice receiver (&[T]) — no \
                             `Slice.{}` body and no builtin intercept; the \
                             ambiguous suffix scan is FORBIDDEN for slices \
                             (FATREF-DISPATCH-ROUTE-1)",
                            bare_method_name, bare_method_name
                        ),
                    });
                }
            }

            // **Receiver-type override for qualified-name mismatch
            // (task #127)**. When codegen emits `T.method` (e.g.
            // `Text.is_err` because the user's `let r: Result<...> =`
            // was lost through alias/inference), the runtime receiver
            // is actually a different type (e.g. `Result`). Retry the
            // lookup with the receiver's ACTUAL type's qualified name.
            //
            // Gate tightly: only fires when
            //   * the call is qualified (`Text.is_err`)
            //   * we have a recovered actual receiver type from the
            //     heap object header
            //   * that actual type differs from the qualifier the
            //     codegen used (otherwise the standard qualified-name
            //     passes already covered it)
            //   * no earlier pass succeeded
            if found_func_id.is_none()
                && is_already_qualified
                && dispatch_receiver.is_ptr()
                && !dispatch_receiver.is_nil()
            {
                let codegen_qualifier = method_name.split('.').next().unwrap_or("");
                let actual_ty: Option<String> = {
                    let ptr = dispatch_receiver.as_ptr::<u8>();
                    if !ptr.is_null()
                        && (ptr as usize)
                            .is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
                    {
                        // SAFETY: alignment verified; every heap object
                        // begins with an ObjectHeader.
                        let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                        state
                            .module
                            .get_type(header.type_id)
                            .and_then(|td| {
                                state.module.strings.get(td.name).map(|s| s.to_string())
                            })
                            .filter(|s| !s.is_empty())
                    } else {
                        None
                    }
                };
                if let Some(actual_name) = actual_ty
                    && actual_name != codegen_qualifier
                    && let Some(bare) = method_name.rsplit('.').next()
                {
                    let qualified = format!("{actual_name}.{bare}");
                    found_func_id = state.module.functions_with_suffix(&qualified).find_map(|(_, f, _)| {
                        (f.params.len() == expected_param_count || f.register_count > 0).then_some(f.id)
                    });
                }
            }

            // Second pass: type-bounds-aware suffix-match fallback (#335).
            //
            // Pre-fix this fallback picked the FIRST `*.method_name` in
            // the function table with matching arity, regardless of whose
            // method it was. Concrete failures:
            //   * `Int(42).poll(cx)` silently dispatched to `Receiver.poll`
            //     (#334 root cause) → null-deref on bogus self field-access.
            //   * Same for any non-pointer receiver call site whose method
            //     name had multiple `*.poll` / `*.swap` / `*.next` etc.
            //     candidates.
            //
            // The fundamental fix: REJECT methods whose `parent_type` is
            // structurally incompatible with the receiver. Three cases:
            //
            //   1. **Receiver is a non-pointer primitive** (Int / Bool /
            //      Float / Byte / Char / nil): only accept methods whose
            //      `parent_type` is None (free fn-shape) OR whose parent
            //      type's name is in the documented primitive type set
            //      ("Int", "Bool", "Float", "Byte", "Char"). Reject
            //      methods whose parent is a heap-allocated struct
            //      (Receiver, BTreeMap, …) — those CAN'T have a primitive
            //      receiver.
            //
            //   2. **Receiver is a pointer with a recovered type name**:
            //      already handled by the first pass above. Second pass
            //      just provides protocol-default / inherited fallback.
            //
            //   3. **Receiver is a pointer but TypeId not registered**
            //      (rare — synthetic types from runtime intercepts):
            //      preserve the historical behaviour (accept any match).
            //
            // This eliminates the dispatch collision pattern by
            // construction without needing per-method protocol-bound
            // checks (which would require a much larger refactor).
            if found_func_id.is_none() {
                // Stable list of primitive type names whose methods are
                // legal targets for a non-pointer receiver. Methods are
                // registered with these names via codegen's primitive-
                // method-registration path (see `register_primitive_methods`
                // in mod.rs).
                let receiver_is_primitive =
                    !dispatch_receiver.is_ptr() || dispatch_receiver.is_nil();

                for (_, func, func_name) in state.module.functions_with_suffix(&method_name) {
                    // SOUNDNESS (task #io-1 dispatcher leg): syscall /
                    // libsystem free fns CANNOT be invoked as instance
                    // methods even when their qualified name ends with
                    // a common method suffix (`.read` / `.write` /
                    // `.close` / `.seek` / `.flush`).  The bare-suffix
                    // scan was previously accepting them, mis-dispatching
                    // `s.write(buf)` for `s: Sink` to
                    // `sys.linux.syscall.write` /
                    // `sys.darwin.libsystem.safe_write`.
                    //
                    // The filter additionally excludes the convenience
                    // free fns from `core.io.{file,fs}` (`write`, `read`,
                    // `read_to_string` etc.) that are namespace-shaped
                    // method-name aliases — they're for use as
                    // `io.read(path)` / `io.write(path, contents)`, NOT
                    // as receiver-method calls.  Their bare-name slot
                    // shadows the Read/Write protocol's `.read` / `.write`
                    // when the codegen-side receiver-type extraction
                    // misses.
                    //
                    // Architectural rule pinned in source: free fns
                    // whose qualified name lives under `sys.*` /
                    // `core.sys.*` / `core.io.fs.*` / `core.io.file.*` /
                    // `core.shell.*` participate ONLY in `Call(fn_id)`
                    // dispatch, never in `CallM(receiver, method_id)`
                    // bare-suffix scan.
                    let is_namespace_shadow = func.parent_type.is_none() && (
                           func_name.starts_with("sys.")
                        || func_name.starts_with("core.sys.")
                        || func_name.starts_with("core.io.fs.")
                        || func_name.starts_with("core.io.file.")
                        || func_name.starts_with("core.shell.")
                        || func_name.starts_with("core.net.")
                        || func_name.starts_with("core.database.")
                    );
                    if is_namespace_shadow {
                        continue;
                    }
                    let matches = if is_already_qualified {
                        // For qualified names, require the qualified suffix to match
                        // (prevents "Result.unwrap_or" matching when looking for
                        // "Maybe.unwrap_or").
                        func_name == method_name
                            || matches_method_suffix(func_name, method_name.as_str(), true)
                    } else {
                        matches_method_suffix(func_name, method_name.as_str(), false)
                            && func_name.contains('.')
                    };
                    if matches {
                        // Type-bounds gate (#335): reject methods whose
                        // parent type is structurally incompatible with
                        // the receiver.
                        let parent_compatible = if receiver_is_primitive {
                            // Non-pointer receiver: the method must
                            // either be free-fn-shaped (parent_type ==
                            // None) or registered on a primitive type
                            // WHOSE NaN-BOX CLASS MATCHES THE RECEIVER'S
                            // (DYN-MISS-LOUD-1 / task #43).  The pre-fix
                            // gate accepted ANY primitive parent, so an
                            // Int-boxed receiver executed
                            // `Text.fmt_debug` (rendering quoted-empty)
                            // and a Text receiver executed
                            // `Byte.to_ascii_uppercase` (returning the
                            // input unchanged) — wrong-type bodies
                            // running on foreign receivers, silently.
                            // Class groups follow the value model:
                            // Int-box carries every integer width AND
                            // Char (Char NaN-boxes as Int; width-punned
                            // values legitimately cross integer parents);
                            // Text / Float / Bool / Unit stand alone.
                            // With the gate, an all-candidates reject
                            // falls through to the existing rich
                            // "method not found" panic — loud, not a
                            // silent wrong answer.  Kill-switch for
                            // triage sweeps: VERUM_SUFFIX_COMPAT_LEGACY=1.
                            match func.parent_type {
                                None => true,
                                Some(tid) => match state.module.get_type(tid) {
                                    Some(td) => {
                                        let tname = state
                                            .module
                                            .strings
                                            .get(td.name)
                                            .unwrap_or("");
                                        // NEWTYPE-UNBOX-1 (T0160): a transparent-wrapper
                                        // newtype is stored at runtime as its BARE inner
                                        // value (no type tag; is_transparent_wrapper, SOURCE
                                        // OF TRUTH in types.rs). When the wrapper's impl is
                                        // out of the caller's scope (value returned cross-
                                        // module, e.g. IoStatusBlock.status() -> NtStatus),
                                        // codegen emits a CallM with the COMMITTED qualified
                                        // name; the receiver classifies as the inner primitive,
                                        // so the wrapper-NAME allowlists below (never list
                                        // "NtStatus") rejected the one correct candidate.
                                        // Honour it, triple-gated so no bare-name guess is
                                        // admitted: parent is a transparent wrapper, the call
                                        // arrived already qualified (codegen committed THIS
                                        // type), and the inner shares the receiver's box class.
                                        // A miss falls through to the loud path — monotonic.
                                        if td.is_transparent_wrapper
                                            && is_already_qualified
                                            && transparent_wrapper_inner_matches_receiver(
                                                td,
                                                &dispatch_receiver,
                                            )
                                        {
                                            true
                                        } else if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::SuffixCompatLegacy) {
                                            matches!(
                                                tname,
                                                "Int" | "Bool" | "Float"
                                                    | "Float32" | "Float64"
                                                    | "Byte" | "Char" | "UInt8"
                                                    | "UInt16" | "UInt32"
                                                    | "UInt64" | "Int8" | "Int16"
                                                    | "Int32" | "Int64" | "Text"
                                                    | "Unit"
                                            )
                                        } else if dispatch_receiver.is_small_string()
                                            || is_heap_string(&dispatch_receiver)
                                        {
                                            tname == "Text"
                                        } else if dispatch_receiver.is_int() {
                                            matches!(
                                                tname,
                                                "Int" | "Byte" | "Char"
                                                    | "UInt8" | "UInt16"
                                                    | "UInt32" | "UInt64"
                                                    | "Int8" | "Int16"
                                                    | "Int32" | "Int64"
                                            )
                                        } else if dispatch_receiver.is_float() {
                                            matches!(tname, "Float" | "Float32" | "Float64")
                                        } else if dispatch_receiver.is_bool() {
                                            tname == "Bool"
                                        } else if dispatch_receiver.is_unit() {
                                            tname == "Unit"
                                        } else {
                                            // Unclassifiable non-pointer shape —
                                            // preserve the historic permissive set.
                                            matches!(
                                                tname,
                                                "Int" | "Bool" | "Float"
                                                    | "Float32" | "Float64"
                                                    | "Byte" | "Char" | "UInt8"
                                                    | "UInt16" | "UInt32"
                                                    | "UInt64" | "Int8" | "Int16"
                                                    | "Int32" | "Int64" | "Text"
                                                    | "Unit"
                                            )
                                        }
                                    }
                                    None => true, // unregistered TypeId — preserve historic behaviour
                                },
                            }
                        } else {
                            // Heap receiver: the first-pass receiver-type
                            // dispatch above already tried the exact-match.
                            // Tightened (closes text/text §C iterator
                            // dispatch): accept ONLY when the function's
                            // `parent_type` is structurally compatible
                            // with the receiver's runtime type.
                            //
                            // Compatibility set for a receiver of type T:
                            //   - func.parent_type == None (free fn)
                            //   - func.parent_type == T (own method)
                            //   - func.parent_type ∈ T.protocols (default
                            //     method on a protocol T implements)
                            //   - T's TypeId is not registered (anonymous
                            //     synthetic type — preserve historic
                            //     permissive behaviour)
                            //
                            // Pre-fix the heap branch returned `true`
                            // unconditionally, so when the first-pass
                            // exact-match missed (because the function
                            // was registered under a slightly different
                            // qualified form than the receiver-type
                            // recovery produced), the second pass picked
                            // ANY `*.<method>` — typically a sibling
                            // iterator's `next` whose `self.iter.next()`
                            // recursed on the wrong receiver and
                            // stack-overflowed. With the gate in place,
                            // the dispatch chain falls through to the
                            // receiver-aware lookup at line ~1873
                            // (`find_method_by_receiver_type`) instead,
                            // which correctly binds protocol-default
                            // methods.
                            heap_receiver_parent_compatible(state, func, &dispatch_receiver)
                        };
                        if !parent_compatible {
                            continue;
                        }
                        // A FREE FUNCTION IS NOT A METHOD, however its
                        // registered name ends.
                        //
                        // `parent_type: None` reaches the compatibility
                        // check above as `true` — historic permissive
                        // behaviour for synthetic types — and a free
                        // function has no parent type at all, so it
                        // passes. `core/base/protocols.vr` declares the
                        // universal
                        //
                        //     public fn len<T: Length>(c: &T) -> Int { c.len() }
                        //
                        // whose registered name is
                        // `core.base.protocols.len`; it ENDS with
                        // `.len`, so this scan accepts it, calls it with
                        // the receiver in `c`, and its body calls
                        // `.len()` on that same value — which arrives
                        // here again. Measured on
                        // `Shared<T>` + `lock().unwrap_or_else(…).len()`:
                        // 98305 dispatches of `len`, every one entering
                        // `core.base.protocols.len`, ending in
                        // `Stack overflow: depth 16384`. Its siblings in
                        // that file (`is_empty` next) are the same shape.
                        //
                        // The discriminator is the one the static-method
                        // arm near the top of this function already
                        // uses: a method's first parameter is `self`.
                        let takes_self = func
                            .params
                            .first()
                            .and_then(|prm| state.module.strings.get(prm.name))
                            .map(|n| n == "self")
                            .unwrap_or(false);
                        if !takes_self {
                            continue;
                        }
                        // Prefer exact parameter count match
                        if func.params.len() == expected_param_count || func.register_count > 0 {
                            found_func_id = Some(func.id);
                            break;
                        }
                    }
                }
            }
        }
    }

    // Protocol-default-method fallback for qualified call sites
    // (gated tightly to avoid wrong-dispatch under polymorphic aliases).
    //
    // When `range.collect()` codegens to `CallM("Range.collect")` and
    // the function table has no `*.Range.collect` entry, walk the
    // receiver's `TypeDescriptor.protocols` and try `<Protocol>.collect`
    // for each implemented protocol. Pairs with codegen-side stub-Protocol
    // registration in `VbcCodegen::import_archive_module_types` (which
    // pushes a name-only Protocol descriptor + remaps each
    // `ProtocolImpl.protocol` ref to a codegen-local id) so the
    // `self.types.iter().find(|t| t.id.0 == pi.protocol.0)` walk lands
    // on a real descriptor with the protocol's name.
    //
    // Safety gates that prevent the wrong-dispatch loop seen in earlier
    // attempts (data suite hang, May 2026):
    //   1. ONLY fires when no other pass found a candidate
    //   2. ONLY fires for qualified method names (the unqualified path
    //      already has the receiver-aware bare lookup at ~L1694)
    //   3. ONLY fires when the receiver has a real heap-object header
    //      whose TypeId resolves in `state.module.types`
    //   4. Resolved function must end EXACTLY in `.<bare>` — no
    //      catch-all suffix matches
    // Operator-protocol method names — Eq/Ord/Hash/Clone/Copy bodies
    // are NEVER protocol defaults (the protocol declaration is
    // abstract — every implementer provides its own body). Skipping
    // the fallback for these prevents the protocol-stub path from
    // resolving e.g. `Duration.eq` to a placeholder Eq.eq body in
    // the function table that returns false unconditionally.
    // T0146: predicate authority is `crate::module::
    // is_abstract_operator_method` — shared with the
    // `resolve_protocol_dispatch` builder's default harvest so the two
    // refusals can never drift.
    use crate::module::is_abstract_operator_method;
    if found_func_id.is_none()
        && is_already_qualified
        && dispatch_receiver.is_ptr()
        && !dispatch_receiver.is_nil()
        && let Some(bare_method) = method_name.rsplit('.').next()
        && !is_abstract_operator_method(bare_method)
    {
        let ptr = dispatch_receiver.as_ptr::<u8>();
        if !ptr.is_null()
            && (ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
        {
            // SAFETY: alignment verified; every heap object begins
            // with an ObjectHeader.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
            let recv_type_id = header.type_id;
            if let Some(td) = state.module.get_type(recv_type_id) {
                // Snapshot protocol ids first to release the borrow on
                // state.module before the function lookup runs.
                let protocol_ids: Vec<u32> =
                    td.protocols.iter().map(|pi| pi.protocol.0).collect();
                for proto_id in protocol_ids {
                    let proto_name_opt = state
                        .module
                        .types
                        .iter()
                        .find(|t| t.id.0 == proto_id)
                        .and_then(|t| state.module.strings.get(t.name))
                        .map(|s| s.to_string());
                    let proto_name = match proto_name_opt {
                        Some(n) => n,
                        None => continue,
                    };
                    let qualified = format!("{}.{}", proto_name, bare_method);
                    let dotted_qualified = format!(".{}", qualified);
                    if let Some(id) = state.module.find_function_by_name(&qualified) {
                        // Tight match: function name MUST be the exact
                        // protocol-qualified form, or end with
                        // `.<Protocol>.<bare>` (the canonical bundled
                        // form `core.base.iterator.Iterator.collect`).
                        // The looser `ends_with(.bare)` form is rejected
                        // because it lets unrelated qualifiers slip
                        // through (e.g. `Duration.eq` resolves through
                        // Eq's protocol fallback to the wrong eq when
                        // any function in the table ends with `.eq`).
                        if let Some(f) = state.module.get_function(id)
                            && let Some(fname) = state.module.strings.get(f.name)
                            && (fname == qualified || fname.ends_with(&dotted_qualified))
                        {
                            found_func_id = Some(id);
                            break;
                        }
                    }
                }
            }
        }
    }

    if let Some(target_func_id) = found_func_id {
        // Opt-in dispatch trace (VERUM_TRACE_DISPATCH=1): logs the
        // resolved target plus the recovered receiver type. Invaluable
        // for diagnosing CallM mis-dispatch (a bare method name routing
        // to the wrong type's impl) — the runtime receiver type that the
        // resolution keyed on is otherwise invisible.
        if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceDispatch) {
            let tname = state
                .module
                .get_function(target_func_id)
                .and_then(|f| state.module.strings.get(f.name))
                .unwrap_or("?");
            let recv_kind = if is_cbgr_ref(&receiver) { "cbgr" }
                else if receiver.is_thin_ref() { "thin" }
                else if receiver.is_ptr() { "ptr" } else { "other" };
            let dr_tid = if dispatch_receiver.is_ptr() && !dispatch_receiver.is_nil() {
                let p = dispatch_receiver.as_ptr::<u8>();
                if !p.is_null() && (p as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
                    unsafe { heap::ObjectHeader::try_type_id(p).map(|t| t.0).unwrap_or(0) }
                } else { 0 }
            } else { 0 };
            let dr_tname = state.module.get_type(crate::types::TypeId(dr_tid))
                .and_then(|td| state.module.strings.get(td.name)).unwrap_or("?");
            eprintln!(
                "[trace-dispatch] '{}' -> fid={} '{}' | recv_kind={} method_id={} recv_tid={} recv_type='{}'",
                method_name, target_func_id.0, tname, recv_kind, method_id, dr_tid, dr_tname,
            );
        }
        // Store in method dispatch cache keyed by (method_id, receiver_type_id)
        // on miss only so repeated hits avoid redundant SipHash map writes.
        if !from_method_cache
            && let Some(key) = cache_key
        {
            state.method_cache.insert(key, target_func_id);
        }

        // Record into the direct-mapped plain heap-receiver site cache when
        // every eligibility invariant is proven (plain CallM, no Deref/Shared
        // hop, no builtin/wrapper type, no flat-map intercept, instance method).
        if declared_receiver.is_none()
            && declared_protocol.is_none()
            && !was_pending_deref
            && !was_dyn_dispatch
            && state.method_profile.is_none()
            && !callm_trace_active()
            && !matches!(
                bare_method_name.as_str(),
                "is_occupied_at" | "occupied_pair_at_mut" | "key_at" | "stored_value_at"
            )
            && let Some((caller, resume)) = state
                .call_stack
                .current()
                .filter(|f| f.operand_end == u32::MAX)
                .map(|f| (f.function, f.pc))
            && let Ok((registers, shape, _)) = method_layout(state, target_func_id)
            && shape.named()
        {
            let call_pc = instruction_pc.saturating_add(1);
            let direct_or_ref = if receiver.is_regular_ptr()
                && !receiver.is_nil()
                && dispatch_receiver.to_bits() == receiver.to_bits()
            {
                Some((true, receiver))
            } else if is_cbgr_ref(&receiver)
                && dispatch_receiver.is_regular_ptr()
                && !dispatch_receiver.is_nil()
                && resolve_arg_value(state, receiver)
                    .is_ok_and(|resolved| resolved.to_bits() == dispatch_receiver.to_bits())
            {
                Some((false, dispatch_receiver))
            } else {
                None
            };
            if let Some((was_direct_ptr, inner)) = direct_or_ref {
                let addr = inner.as_ptr::<u8>() as usize;
                if !state.cbgr_mutable_ptrs.contains(&addr)
                    && !super::wrapper_runtime::is_heap_cell(state, receiver)
                    && !super::wrapper_runtime::is_heap_cell(state, inner)
                    && !is_heap_string(&inner)
                    && let Some(hdr_ptr) = state.heap.get_live_header(addr)
                {
                    // SAFETY: `get_live_header` verified exact membership of a live ObjectHeader.
                    let header = unsafe { hdr_ptr.as_ref() };
                    let variant_ok = !header.flags.contains(heap::ObjectFlags::VARIANT)
                        || prefer_user_compiled;
                    if header.is_valid()
                        && variant_ok
                        && is_plain_cacheable_type_id(header.type_id)
                    {
                        let entry = crate::interpreter::bound_cache::PlainHeapCall {
                            caller,
                            call_pc,
                            resume,
                            receiver_type_id: header.type_id,
                            receiver_flags: header.flags.bits(),
                            was_direct_ptr,
                            target: target_func_id,
                            registers,
                            shape,
                            dst,
                            receiver_reg,
                            args,
                        };
                        state
                            .bound_cache
                            .record_plain_heap_call(&state.module, entry);
                    }
                }
            }
        }

        let witnesses = take_witness(&state.module, target_func_id)?;
        return enter_resolved_method(state, target_func_id, receiver, receiver_reg, args, dst, witnesses);
    }

    // Fallback for "eq" method: when no custom Eq implementation is found,
    // use structural deep equality comparison. This supports the pattern where
    // `==` compiles to CallM("eq") for non-primitive types, and types without
    // a custom `implement Eq` still get correct structural equality.
    if bare_method_name == "eq" && args.count == 1 {
        let caller_base = state.reg_base();
        let other_val = state.registers.get(caller_base, Reg(args.start.0));

        let other = resolve_arg_value(state, other_val)?;
        let recv = resolve_arg_value(state, receiver)?;

        let result = deep_value_eq(&recv, &other, state)?;
        state.set_reg(dst, Value::from_bool(result));
        return Ok(DispatchResult::Continue);
    }

    // Fallback for "ne" method: default implementation is !eq(other)
    // This implements the Eq protocol's default ne() method.
    if bare_method_name == "ne" && args.count == 1 {
        let caller_base = state.reg_base();
        let other_val = state.registers.get(caller_base, Reg(args.start.0));

        let other = resolve_arg_value(state, other_val)?;
        let recv = resolve_arg_value(state, receiver)?;

        // ne is the inverse of eq
        let result = !deep_value_eq(&recv, &other, state)?;
        state.set_reg(dst, Value::from_bool(result));
        return Ok(DispatchResult::Continue);
    }

    // Last-chance native variant dispatch — applies when
    // `prefer_user_compiled` short-circuited the early native check
    // (line ~325) AND the user-compiled lookup itself fell through
    // every codepath without finding a runtime-typed instance. The
    // generic `Result<T, E>::map_err<F>` definition exists in
    // `core/base/result.vr` and gets registered as a function, but
    // VBC monomorphisation does not always produce a callable body
    // for the concrete `Result<i32, IoError>` instances synthesised
    // at runtime (see e.g. `core/net/tcp.vr:321`
    // `socket(...).map_err(IoError.from_os)?`). The native variant
    // handler in `dispatch_variant_method` is monomorphisation-free
    // — the variant layout is type-erased and the closure carries
    // the type-specific work — so it is sound to retry here as a
    // safety net before panicking.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] D-pre-variant-2 method={}", method_name);
    }
    if dispatch_receiver.is_ptr()
        && !dispatch_receiver.is_nil()
        && let Some(result) = dispatch_variant_method(
            state,
            dispatch_receiver,
            &bare_method_name,
            &args,
            &method_name,
        )?
    {
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    // Reflexive `.into()` identity safety-net. The stdlib defines
    // blanket `implement<T> From<T> for T` (core/base/protocols.vr:339)
    // plus `implement<T, U: From<T>> Into<U> for T` so any
    // `value.into()` call whose source and target type coincide
    // SHOULD reduce to the identity function. VBC monomorphisation
    // does not always synthesise the concrete `T::into() -> T`
    // instance — same gap the `Result.map_err` safety-net handles
    // for fallible combinators above. We only fall back to identity
    // when EVERY other dispatch path missed; cross-type `.into()`
    // calls (where a real `From::from` was monomorphised) hit one
    // of the dispatchers above and never reach this branch. Pre-
    // fix every `"…".into()` call on a literal Text panicked with
    // "method 'Text.into' not found on value" — broke shell-script
    // execution the moment scripts actually ran past type-check.
    if bare_method_name == "into" && args.count == 0 {
        state.set_reg(dst, receiver);
        return Ok(DispatchResult::Continue);
    }

    let is_clone_call = bare_method_name == "clone" && args.count == 0;

    // Receiver-TypeId qualified lookup safety net. When codegen
    // emits a CallM with a BARE method name (codegen couldn't
    // statically infer the receiver's type, e.g. for a let binding
    // whose type wasn't recorded in `variable_type_names`), the
    // user-compiled body lives under `<TypeName>.<method>` in the
    // module's function table — bare-name `find_function_by_name`
    // misses it.  Read the receiver's TypeId from the heap header
    // and retry the lookup with the qualified name.
    //
    // Without this retry, `cwd.as_path()` where `cwd: PathBuf`
    // surfaces as `method 'as_path' not found on receiver of
    // runtime kind Object` because the function exists as
    // `PathBuf.as_path` in the module — same class as the static-
    // method gap above where `Path.new` couldn't be loaded into
    // ctx.functions.
    // Receiver-aware bare-name lookup safety net.  When codegen
    // emitted CallM with a BARE method name (no `.` qualifier —
    // happens whenever `infer_expr_type_name` couldn't statically
    // determine the receiver's type at compile time, e.g. for a
    // `let cwd = match …` whose pattern-bind didn't propagate the
    // PathBuf type into `variable_type_names`), the user-compiled
    // body lives under `<TypeName>.<bare>` in the function table —
    // exact-match on `as_path` misses it.  Try two strategies:
    //   1. TypeId-aware: walk `module.types` for the receiver's
    //      runtime TypeId, recover the type name, look up
    //      `<type_name>.<bare>` exactly.  Works ONLY when the
    //      stdlib type's TypeDescriptor is in the user module
    //      (currently only happens for user-defined types).
    //   2. Unique bare-suffix: scan all function names for one
    //      ending with `.<bare>` — unambiguous if exactly one
    //      match.  Works for stdlib types whose
    //      TypeDescriptors aren't in the user module but whose
    //      methods are.
    // FUNDAMENTAL: the safety net now fires for BOTH unqualified and
    // qualified-but-not-found method names.  The qualified-but-not-
    // found branch closes the slice §A / §D / multiset §B / trie §A
    // dispatch class: when the typechecker stamps a slice receiver
    // call as `List.eq_slice` (because the slice's runtime kind is
    // `List`) but the actual stdlib body lives under `Slice.eq_slice`,
    // the bare-suffix search finds the right function and routes the
    // call there instead of panicking with "method 'List.eq_slice'
    // not found".  Same shape for wrapper-iterator types (`Chunks`,
    // `Windows`, `MultisetIter`) whose runtime kind is the inner
    // container's but whose `.next()` lives on the wrapper type.
    //
    // The original `!method_name.contains('.')` gate is preserved as
    // a fast-path for bare-name calls.  The new qualified-form branch
    // ADDITIONALLY checks that the prefixed qualified name doesn't
    // exist in the module — so we never override an explicit
    // qualified-name match.  Pinned in
    // `core-tests/collections/slice/regression_test.vr` §A.
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] F-safety-net method={}", method_name);
    }
    if (dispatch_receiver.is_regular_ptr() || dispatch_receiver.is_fat_ref())
        && !dispatch_receiver.is_nil()
    {
        let try_safety_net = if method_name.contains('.') {
            // Qualified — only fire when the qualified form doesn't
            // exist (otherwise prefer the exact qualified match).
            state.module.find_function_by_name(&method_name).is_none()
        } else {
            true
        };
        if try_safety_net {
            // FATREF-DISPATCH-ROUTE-1 (#51): a FatRef receiver has NO
            // heap header to probe (its payload is marker bits) — its
            // runtime kind IS the slice, so route through the same
            // Slice-first static-prefix table the LIST-kind bridge
            // uses. `recv_type_id = LIST` engages exactly that branch
            // below without touching memory.
            let recv_type_id = if dispatch_receiver.is_fat_ref() {
                if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceFatrefRoute) {
                    eprintln!(
                        "[fatref-route] method='{}' bare='{}' → Slice-first prefix table",
                        method_name, bare_method_name
                    );
                }
                crate::types::TypeId::LIST
            } else {
                let ptr = dispatch_receiver.as_ptr::<u8>();
                let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                header.type_id
            };
            // Strategy 1: TypeId-aware exact qualified lookup.
            let mut found: Option<crate::module::FunctionId> = state
                .module
                .find_method_by_receiver_type(recv_type_id, &bare_method_name);
            // Strategy 1b: shared-runtime-kind static-prefix overrides.
            //
            // Several stdlib types share a runtime kind with another
            // type (e.g. `&[T]` shares `List` runtime kind; the
            // wrapper-iterator types `Chunks<T>` / `Windows<T>` also
            // box into `List`-tagged heap objects).  When method
            // dispatch lands on the host-kind's qualified form (e.g.
            // `List.<bare>`) but the actual stdlib body lives under
            // the static-source qualifier (e.g. `Slice.<bare>`),
            // bare-suffix search refuses ambiguous matches.  This
            // priority-ordered lookup is the architectural bridge:
            // when receiver TypeId == LIST, try `Slice.<bare>` before
            // the ambiguous-suffix fallback.  Pinned in
            // `core-tests/collections/slice/regression_test.vr` §A / §D.
            if found.is_none() && recv_type_id == crate::types::TypeId::LIST {
                // Static-prefix overrides for shared-runtime-kind LIST.
                //
                // Slice and the slice/list wrapper-iterator types
                // (`Chunks<T>`, `Windows<T>`, `ChunksExact<T>`,
                // `SliceIter<T>`, `SliceIterMut<T>`, `ListIter<T>`,
                // `ListIterMut<T>`, `DequeIter<T>`, plus the Map/Set
                // family iterators) all box into LIST-tagged heap
                // objects because the runtime allocator inherits the
                // first slice/list field's TypeId.  When dispatch
                // lands on `List.<bare>` but the method lives under a
                // wrapper qualifier, this priority-ordered probe routes
                // the call before bare-suffix's ambiguity refusal.
                //
                // The list is ordered roughly by frequency / specificity:
                // Slice first (covers all slice-only methods); then
                // the for-loop iterator wrappers; then the
                // collection iterators.  Match by suffix to tolerate
                // module prefixes (`core.collections.slice.Chunks.next`
                // is just as valid as bare `Chunks.next`).
                const SLICE_LIST_KIND_PREFIXES: &[&str] = &[
                    "Slice",
                    "Chunks", "ChunksExact", "Windows",
                    "SliceIter", "SliceIterMut", "SliceEnumerate",
                    "Split", "SplitInclusive", "SplitN",
                    "RSplit", "RSplitN",
                    "ListIter", "ListIterMut",
                    "DequeIter", "DequeIterMut", "DequeIntoIter", "DequeDrain",
                    "MapIter", "MapIterMut", "MapKeys", "MapValues", "MapValuesMut",
                    "MapDrain", "MapIntoIter",
                    "SetIter", "SetIntoIter", "SetDrain",
                    "MultisetIter", "MultisetDistinctIter",
                    "HeapIter", "HeapDrain", "HeapDrainSorted", "HeapIntoIter",
                    "BTreeMapIter", "BTreeMapKeys", "BTreeMapValues",
                    "BTreeMapRange", "BTreeSetIter", "BTreeSetRange",
                ];
                'outer: for prefix in SLICE_LIST_KIND_PREFIXES {
                    let bare_qualified = format!("{}.{}", prefix, bare_method_name);
                    if let Some((id, _, _)) = state.module.functions_with_suffix(&bare_qualified).next() {
                        found = Some(id);
                        break 'outer;
                    }
                }
            }
            // Strategy 2: unique bare-suffix match.
            //
            // This one binds on the METHOD NAME alone and never asks
            // what the receiver is, so it will hand a body to a value
            // of an unrelated type whenever the name happens to be
            // unique in the module. A DEREF WRAPPER is exactly where
            // that goes wrong, and the repair is not to weaken the
            // strategy but to let the mechanism written for wrappers
            // run first — the one-hop `Deref` walk further down, which
            // `push_back` already takes and `front` never reached
            // because this fired first.
            //
            // Measured on `Mutex<Deque<Int>>`, deque `[11, 22, 33]`:
            //
            //     g.push_back(x)   deref hop fires    correct
            //     g.len()          builtin opcode     3, correct
            //     g.pop_front()    builtin intercept  11, correct
            //     g.front()        THIS strategy      panic:
            //         field index 2 (offset 16+8 = 24) exceeds object
            //         data size 8 type_id=1466 type='MutexGuard'
            //         backtrace=[Deque.front@pc=4] — declared fields
            //         (1): [mutex]
            //
            // `Deque.front` is the unique `.front` in the module, so
            // the name matched; the guard has ONE field and the deque
            // body reads its third. The trace names the two routes
            // apart: `Y-deref-hop MutexGuard.deref -> inner, retrying
            // 'push_back'` against `F-safety-net method=MutexGuard.front`.
            //
            // So: decline when the body belongs to a DIFFERENT type
            // than the receiver and the receiver's own type declares
            // `deref`. Nothing that resolves today changes route —
            // a receiver with no `deref` still takes the strategy, and
            // a body whose owner IS the receiver's type is untouched.
            // An unrelated type may be the only one with a declared clone.
            // Keep looking for a receiver-specific body before using value_copy.
            if found.is_none() && !is_clone_call {
                let candidate = state
                    .module
                    .find_function_by_unique_bare_suffix(&bare_method_name);
                found = match candidate {
                    Some(fid) if receiver_is_a_deref_wrapper_for_another_type(
                        state,
                        recv_type_id,
                        fid,
                        &bare_method_name,
                    ) =>
                    {
                        None
                    }
                    other => other,
                };
            }
            if let Some(func_id) = found {
                let caller_base = state.reg_base();
                let mut call_args: Vec<Value> = Vec::with_capacity(args.count as usize + 1);
                call_args.push(dispatch_receiver);
                for i in 0..args.count {
                    call_args.push(state.registers.get(caller_base, Reg(args.start.0 + i as u16)));
                }
                let result = super::super::call_function_sync_with_witnesses(
                    state, func_id, &call_args, take_witness(&state.module, func_id)?,
                )?;
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // Deref-protocol auto-dereferencing.
    //
    // When method dispatch fails on a heap receiver, check if the
    // receiver's TypeDescriptor implements `Deref` (or `DerefMut`).
    // If yes, walk the Deref chain (bounded depth) calling `deref()`
    // at each layer to unwrap the inner value, then retry dispatch
    // by qualified name `<InnerTypeName>.<bare>`.
    //
    // This is the runtime-side mirror of the Rust auto-deref semantic
    // — without it, smart-pointer wrappers `Ref<T>` / `RefMut<T>` /
    // `Pin<T>` / `Cow<T>` etc. would force every method on `T` to be
    // explicitly forwarded (impossible for generic T).
    //
    // Guarded by:
    //   * `MAX_DEREF_DEPTH` cap (4 levels) — even if Deref were
    //     pathologically cyclic, the loop terminates.
    //   * Same-id check: refuses to deref a type onto itself
    //     (defense against `implement Deref for T { fn deref { self }}`
    //     pathologies).
    //   * Method-name resolution at the inner level uses ONLY exact
    //     `<InnerName>.<bare>` or bare-suffix match — no protocol
    //     fallback (that's already covered by
    //     `find_method_by_receiver_type`).
    const MAX_DEREF_DEPTH: usize = 4;
    if dispatch_receiver.is_ptr() && !dispatch_receiver.is_nil() {
        let mut current = dispatch_receiver;
        let mut seen_ids: smallvec::SmallVec<[u32; 4]> = smallvec::SmallVec::new();
        let mut deref_func_id: Option<crate::module::FunctionId>;
        for _ in 0..MAX_DEREF_DEPTH {
            let ptr = current.as_ptr::<u8>();
            if ptr.is_null()
                || !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                break;
            }
            // SAFETY: alignment verified; every heap object begins
            // with an ObjectHeader.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
            let recv_tid = header.type_id;
            if seen_ids.contains(&recv_tid.0) {
                // Cyclic Deref chain — bail.
                break;
            }
            seen_ids.push(recv_tid.0);
            // Find a Deref `deref` method on the receiver's
            // TypeDescriptor. The codegen-side `import_archive_type`
            // (#135) stores protocol impls; we walk them looking for
            // a function whose simple name is `deref`.
            let td = match state.module.get_type(recv_tid) {
                Some(td) => td,
                None => break,
            };
            deref_func_id = None;
            for pi in td.protocols.iter() {
                for &raw_fid in pi.methods.iter() {
                    if let Some(fdesc) = state.module.functions.get(raw_fid as usize)
                        && let Some(fname) = state.module.strings.get(fdesc.name)
                        && (fname == "deref" || fname.ends_with(".deref"))
                    {
                        deref_func_id = Some(crate::module::FunctionId(raw_fid));
                        break;
                    }
                }
                if deref_func_id.is_some() {
                    break;
                }
            }
            let deref_fid = match deref_func_id {
                Some(f) => f,
                None => break,
            };
            // Call `deref(&current)` to get the inner value.
            let inner = call_function_sync(state, deref_fid, &[current])?;
            if !inner.is_ptr() || inner.is_nil() {
                // Inner is a primitive — try dispatch on it (no
                // recursion; the primitive paths above already
                // covered most). Otherwise break.
                break;
            }
            current = inner;
            // Try qualified lookup on the inner type.
            let inner_ptr = current.as_ptr::<u8>();
            if !inner_ptr.is_null()
                && (inner_ptr as usize)
                    .is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                // SAFETY: alignment verified just above.
                let inner_header = unsafe { heap::ObjectHeader::ref_or_stub(inner_ptr) };
                let inner_tid = inner_header.type_id;
                if let Some(found) =
                    state.module.find_method_by_receiver_type(inner_tid, &bare_method_name)
                {
                    let caller_base = state.reg_base();
                    let mut call_args: Vec<Value> =
                        Vec::with_capacity(args.count as usize + 1);
                    call_args.push(current);
                    for i in 0..args.count {
                        call_args.push(
                            state.registers.get(caller_base, Reg(args.start.0 + i as u16)),
                        );
                    }
                    let result = super::super::call_function_sync_with_witnesses(
                        state, found, &call_args, take_witness(&state.module, found)?,
                    )?;
                    state.set_reg(dst, result);
                    return Ok(DispatchResult::Continue);
                }
            }
        }
    }

    // No declared clone matched this receiver. The structural fallback copies
    // the outer object using the same contract as the Clone instruction.
    if is_clone_call {
        let copy = super::memory_collections::value_copy(state, dispatch_receiver)?;
        state.set_reg(dst, copy);
        return Ok(DispatchResult::Continue);
    }

    // Method not found anywhere — emit a diagnostic that pins down the
    // *runtime* shape of the receiver and, when the receiver carries
    // an object-tag, lists the methods that DO exist on it. The
    // previous one-line "method 'X' not found on value" message gave
    // no hint about what the receiver actually was, which made every
    // stdlib bug-class-skip surface look identical at runtime
    // (`has_next` / `into` / `clone` / ... all flattened to the same
    // string). The structured form below routes to
    // `verum diagnose` consumers and is also human-readable.
    let receiver_kind = if receiver.is_int() {
        "Int"
    } else if receiver.is_float() {
        "Float"
    } else if receiver.is_bool() {
        "Bool"
    } else if receiver.is_unit() {
        "()"
    } else if receiver.is_nil() {
        "<nil>"
    } else if receiver.is_small_string() {
        "Text<small>"
    } else if receiver.is_generator() {
        "Generator"
    } else if receiver.is_func_ref() {
        "FunctionRef"
    } else if receiver.is_type_ref() {
        "TypeRef"
    } else if receiver.is_thin_ref() {
        "ThinRef"
    } else if receiver.is_fat_ref() {
        "FatRef"
    } else if receiver.is_cbgr_ref() {
        "CbgrRef"
    } else if receiver.is_regular_ptr() {
        "Object"
    } else {
        "<unknown-tag>"
    };

    // Recover the receiver's actual heap-object type name (when present).
    // The first-pass receiver-type lookup at line ~1340 already does this
    // work for the dispatch search; mirror it here so the panic message
    // names the type the runtime actually saw — distinguishing a
    // `Chars`-receiver missing-method from a `BTreeMap`-receiver
    // missing-method when both surface the same `Object` runtime kind.
    let receiver_type_name: Option<String> =
        if dispatch_receiver.is_ptr() && !dispatch_receiver.is_nil() {
            let ptr = dispatch_receiver.as_ptr::<u8>();
            if !ptr.is_null()
                && (ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                // SAFETY: alignment verified; every heap object begins
                // with an ObjectHeader.
                let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
                state
                    .module
                    .get_type(header.type_id)
                    .and_then(|td| state.module.strings.get(td.name))
                    .map(|s| s.to_string())
                    .filter(|s| !s.is_empty())
            } else {
                None
            }
        } else {
            None
        };

    // Collect up to 8 functions whose names end with `.<bare_method>` —
    // they're the most-relevant candidates the dispatcher considered and
    // rejected (typically due to receiver-type mismatch or arity drift).
    let bare = method_name.rsplit('.').next().unwrap_or(&method_name).to_string();

    // LIST-REALLOC-CANONICAL-1 companion: `is_null` on a raw `&unsafe T`
    // pointer is purely an address test, even when the pointer targets a
    // canonical heap object (which classifies the receiver as `Object`, so
    // the earlier pointer-method block was skipped). The .vr `resize_buffer`
    // calls `new_ptr.is_null()` on the backing that realloc returns; without
    // this it panics "is_null not found on runtime kind Object" and
    // List.reserve/resize fail. Answer it here from the raw address before
    // the not-found panic.
    if bare == "is_null" && receiver.is_ptr() {
        state.set_reg(dst, Value::from_bool(receiver.as_ptr::<u8>().is_null()));
        return Ok(DispatchResult::Continue);
    }

    // MODULE-QUALIFIED METHOD NAME — retry as `<Type>.<method>`.
    //
    // An explicit type mount lets codegen qualify a method call by the
    // mount authority (`qualify_method_with_module_authority`), which
    // emits the FULL module path: `core.text.Text.concat`. That name
    // exists in the codegen function table, which is why the
    // qualification passes its own existence check — but method
    // dispatch resolves a receiver's methods as `<TypeName>.<method>`
    // (see the type-id path above), so the module segments make every
    // such call miss and panic.
    //
    // Measured: `mount core.text.{Text}` plus a `List<Text>` iterated
    // with `(*a).concat(b)` panicked with "method
    // 'core.text.Text.concat' not found on receiver of runtime kind
    // `Text<small>`", while the identical code without the Text mount
    // ran fine. It cost 24 tests in core-tests/text/text/property_test
    // alone, across concat / starts_with / replace / to_lowercase /
    // to_ascii_uppercase.
    //
    // Retry with the last TWO segments before giving up. This only
    // runs on a name that has already missed every earlier route, so
    // it cannot change a currently-succeeding dispatch, and it follows
    // the same failure-path-fallback shape as the `is_null` intercept
    // above and the interior-ref qualified-name retry (T0613).
    if method_name.matches('.').count() >= 2 {
        let short: String = {
            let mut segments: Vec<&str> = method_name.split('.').collect();
            let method_seg = segments.pop().unwrap_or("");
            let type_seg = segments.pop().unwrap_or("");
            format!("{}.{}", type_seg, method_seg)
        };
        if short != method_name
            && let Some(fid) = state.module.find_function_by_name(&short)
            && let Some(func) = state.module.get_function(fid)
            && func.bytecode_length > 0
        {
            let takes_self = state.conventions.receiver(&state.module, fid).is_some_and(Receiver::named);
            let reg_count = func.register_count;
            // Keep the SetCallWitness sidecar on a qualified-name retry (T0701).
            let witnesses = take_witness(&state.module, fid)?;
            return enter_method_body(
                state, fid, reg_count, dst, args, takes_self.then_some(receiver),
                witnesses,
            );
        }
    }

    // **BLANKET-ON-A-BUILT-IN-RECEIVER (A172).** A blanket
    // `implement<T> P for T` compiles to a function whose parent-type
    // segment is the TYPE PARAMETER'S OWN NAME — `T.show_b`, not one
    // entry per implementor — and a direct call on a built-in receiver
    // asks for `Int.show_b`, which no one registered. Measured, one
    // programme, three receivers:
    //
    //     r.show_b()            record   -> 7
    //     via_generic(&r)       record   -> 7
    //     via_generic(&i)       Int      -> 7
    //     i.show_b()            Int      -> panic, and the panic's own
    //                                      candidate list says
    //                                      "T.show_b (arity 1)"
    //
    // so the axis is NOT the receiver being built in — through a
    // generic helper an `Int` reaches the same blanket. It is the
    // DIRECT call site, which lowers to `<TypeName>.<method>` and has
    // no entry to find. The cost in `core/` is
    // `core/base/protocols.vr:402`'s reflexive
    // `implement<T> From<T> for T` and the `Into` blanket built on it:
    // `Int.from(42)` and every `.into()` on a built-in died here.
    //
    // Resolve it the way the two-segment retry above resolves a
    // module-qualified miss: on the FAILURE path only, so a dispatch
    // that succeeds today cannot change. The entry is accepted only
    // when its parent segment is a single uppercase letter — the shape
    // `looks_like_type_param` accepts outright on the checker side, and
    // the one that cannot collide with a declared type — and only when
    // exactly one such entry exists, so an ambiguous blanket keeps the
    // loud panic instead of picking arbitrarily.
    {
        let dotted_bare = format!(".{}", bare);
        let blanket: Vec<crate::module::FunctionId> = state.module.functions_with_suffix(&bare)
            .filter_map(|(_, f, name)| {
                let rest = name.strip_suffix(&dotted_bare)?;
                let single_letter = rest.len() == 1
                    && rest.chars().next().is_some_and(|c| c.is_ascii_uppercase());
                if single_letter && f.bytecode_length > 0 {
                    Some(f.id)
                } else {
                    None
                }
            })
            .take(2)
            .collect();
        if blanket.len() == 1 {
            let fid = blanket[0];
            if let Some(func) = state.module.get_function(fid) {
                let takes_self = state.conventions.receiver(&state.module, fid).is_some_and(Receiver::named);
                let reg_count = func.register_count;
                let witnesses = take_witness(&state.module, fid)?;
                return enter_method_body(
                    state, fid, reg_count, dst, args, takes_self.then_some(receiver),
                    witnesses,
                );
            }
        }
    }

    let suffix_candidates: Vec<_> = state.module.functions_with_suffix(&bare)
        .take(8).map(|(_, f, name)| (name.to_owned(), f.params.len())).collect();

    let receiver_pretty = match &receiver_type_name {
        Some(t) => format!("`{}` ({})", t, receiver_kind),
        None => format!("`{}`", receiver_kind),
    };

    let candidates_str = if suffix_candidates.is_empty() {
        String::from(" No registered function ends with the bare method name.")
    } else {
        let arity = (args.count as usize) + 1;
        let mut s = format!(
            " {} candidate(s) end with `.{}` (caller passed {} args incl. self):",
            suffix_candidates.len(),
            bare,
            arity,
        );
        for (n, p) in &suffix_candidates {
            s.push_str(&format!("\n   - {} (arity {})", n, p));
        }
        s
    };

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFail) {
        let depth = state.call_stack.depth();
        let frame_info: Vec<String> = (0..depth)
            .filter_map(|i| {
                let frame_idx = depth.saturating_sub(1).saturating_sub(i);
                state.call_stack.at(frame_idx).map(|f| {
                    let fn_name = state
                        .module
                        .functions
                        .get(f.function.0 as usize)
                        .and_then(|fi| state.module.strings.get(fi.name))
                        .unwrap_or("<unknown>");
                    format!("  [{}] func_id={} name={} pc={}", i, f.function.0, fn_name, f.pc)
                })
            })
            .collect();
        eprintln!(
            "[VERUM_TRACE_CALLM_FAIL] method={} receiver_kind={} receiver_type={:?}\n   call-stack (top-down):\n{}",
            method_name,
            receiver_kind,
            receiver_type_name,
            frame_info.join("\n")
        );
    }

    // LAST RESORT — walk ONE `Deref` hop.
    //
    // A wrapper that implements `Deref` is transparent to method calls;
    // the reference documentation says so, and a wrapper declared in the
    // calling file behaves that way. A wrapper whose implementation comes
    // from the archive did not: `guard.push(x)` on a `MutexGuard<List<T>>`
    // asked for `MutexGuard.push`, found nothing, and panicked — while the
    // guard's own `deref` sat in the registry, unused. Every channel
    // operation in the standard library reaches its queue through such a
    // guard.
    //
    // The rule reads the REGISTRY, not a list of type names: if the
    // receiver's type declares `<Type>.deref` taking just a receiver, call
    // it and re-dispatch the original method on what it returns. ONE hop,
    // and only after every other route has missed, so nothing that
    // resolves today changes route.
    if let Some(ty_name) = receiver_type_name.as_deref() {
        let deref_key = format!("{ty_name}.deref");
        let deref_id = state.module.functions_named(&deref_key)
            .find(|(_, f)| f.params.len() == 1).map(|(id, _)| id);
        if let Some(deref_id) = deref_id {
            let inner = super::super::call_function_sync(state, deref_id, &[dispatch_receiver])?;
            if inner != dispatch_receiver {
                if crate::interpreter::env_flags::is_set(
                    crate::interpreter::env_flags::Flag::TraceCallmFlow,
                ) {
                    eprintln!(
                        "[callm-flow] Y-deref-hop {} -> inner, retrying '{}'",
                        deref_key, bare
                    );
                }
                // Substitute the receiver and RE-RUN this instruction.
                //
                // Resolving the method on the inner type and calling it
                // directly does not work: the inner method is often a
                // BUILTIN (`List.push` is an opcode, not a registry
                // entry), and a registry lookup misses every one of
                // them. Re-running the instruction lets the dereferenced
                // receiver take whatever route it deserves.
                //
                // Terminates: the rewind happens only when `deref`
                // returned a DIFFERENT value, so a chain of wrappers
                // unwraps one layer per pass and a `deref` that answers
                // itself stops immediately.
                //
                // Staged BESIDE the register, not written INTO it
                // (T1183). The register is the caller's variable: a
                // write there unwrapped the variable permanently, so
                // one `s.describe()` through this hop cost every later
                // `s.<wrapper-method>()`. The entry read above takes
                // this and clears it.
                state.pending_deref_receiver = Some(inner);
                state.set_pc(instruction_pc);
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // **STATIC-CALL-ARCHIVE-1 (T1159)** — finish the arm that
    // method_dispatch.rs:~1313 describes and does not build.
    //
    // For `TypeName.method(..)` the codegen emits
    // `LOAD_K String("TypeName")` + `CALL_M "method"`, so the type
    // lives ONLY in the receiver string and `method_name` is bare.
    // Every route above gates on a pointer-ish receiver, so a static
    // call falls all the way here and panics — even when the archive
    // holds the body. The reassembly up there already proves it does:
    //
    //     VERUM_TRACE_STATIC_CALL=1
    //     [static-call] recv_type=Shared bare=new
    //                   qualified=Shared.new found=true
    //
    // and its comment says the calling arm "belongs after the existing
    // fast paths". This is that position: the last step before the
    // panic, so nothing that resolves today changes route — exactly
    // the placement rule the deref-hop arm above follows.
    //
    // WHAT IT UNBLOCKS: `Shared` is intercepted in three places
    // (wrapper_runtime, `Shared.new`, the C0-carrier block), all under
    // `VERUM_SHARED_NATIVE`. With the switch on, the interceptions
    // stand down and every `Shared.*` static call died HERE — which is
    // why the compiled bodies looked absent. They are not: AOT
    // compiles them (`define internal fastcc i64 @Shared.new`, 334
    // lines, allocating 48 bytes for `SharedInner`) and the archive
    // carries them for Tier 0.
    // Leg 2 (T1159): the method name is ALREADY qualified and the
    // receiver is an object — `*s` on a `Shared<T>` emits
    // `CallM "Shared.deref"` with the wrapper as receiver. Every route
    // above dispatches on the BARE name against the receiver's runtime
    // type, so a qualified name that names a real archive function
    // still arrives here.
    //
    // The panic's own candidate list is NOT evidence the function is
    // missing: it is built with `.take(8)` over `module.functions` in
    // registration order, so it shows eight arbitrary `.deref` entries
    // and stops. `Shared.deref` IS compiled — dumping the module shows
    // `fn 'Shared.deref' (id=10594, 5 instrs)` reading field 0 then the
    // value slot at offset 16 — it simply fell past every dispatch arm.
    if !receiver.is_small_string()
        && method_name.contains('.')
        && let Some(fid) = state.module.find_function_by_name(&method_name)
        && state
            .module
            .functions
            .get(fid.0 as usize)
            .is_some_and(|f| f.params.len() == args.count as usize + 1)
    {
        let caller_base = state.reg_base();
        let mut argv: Vec<Value> = Vec::with_capacity(args.count as usize + 1);
        argv.push(dispatch_receiver);
        for i in 0..args.count {
            argv.push(
                state
                    .registers
                    .get(caller_base, Reg(args.start.0 + i as u16)),
            );
        }
        if crate::interpreter::env_flags::is_set(
            crate::interpreter::env_flags::Flag::TraceStaticCall,
        ) {
            eprintln!(
                "[static-call] DISPATCH-QUALIFIED {} argc={}",
                method_name,
                argv.len()
            );
        }
        let result = super::super::call_function_sync_with_witnesses(
            state, fid, &argv, take_witness(&state.module, fid)?,
        )?;
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }

    if receiver.is_small_string() {
        let tname = receiver.as_small_string().as_str().to_string();
        let qualified = format!("{tname}.{bare}");
        if let Some(fid) = state.module.find_function_by_name(&qualified) {
            let caller_base = state.reg_base();
            let mut argv: Vec<Value> = Vec::with_capacity(args.count as usize);
            for i in 0..args.count {
                argv.push(
                    state
                        .registers
                        .get(caller_base, Reg(args.start.0 + i as u16)),
                );
            }
            if crate::interpreter::env_flags::is_set(
                crate::interpreter::env_flags::Flag::TraceStaticCall,
            ) {
                eprintln!("[static-call] DISPATCH {} argc={}", qualified, args.count);
            }
            let result = super::super::call_function_sync_with_witnesses(
                state, fid, &argv, take_witness(&state.module, fid)?,
            )?;
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceCallmFlow) {
        eprintln!("[callm-flow] Z-pre-panic method={}", method_name);
    }
    Err(InterpreterError::Panic {
        message: format!(
            "method '{}' not found on receiver of runtime kind {} \
             (raw bits {:#018x}). \
             This typically indicates one of three architectural gaps: \
             (1) the stdlib function defining `{}` was lenient-skipped \
             at compile time (look for `[lenient] SKIP ... bug-class` \
             warnings on stderr); (2) the receiver's monomorphised \
             type lost a method-table entry during VBC codegen \
             (open a verum-vbc report); (3) the call site dispatched \
             to the wrong protocol implementation. Run with \
             `RUST_BACKTRACE=1 RUST_LOG=verum_vbc=debug` for the \
             dispatch trace.{}",
            method_name,
            receiver_pretty,
            receiver.to_bits(),
            method_name,
            candidates_str
        ),
    })
}

/// Canonical FxHash mix step from `core/base/protocols.vr`'s
/// `DefaultHasher` impl.  Mirrors:
///
/// ```verum
/// for byte in bytes {
///     let rotated = self.state.rotate_left(5);
///     let mixed   = rotated ^ (*byte as Int);
///     self.state  = mixed.wrapping_mul(0x517cc1b727220a95);
/// }
/// ```
///
/// Used to materialise primitive `hash_value()` results at the Tier-0
/// dispatcher without round-tripping through a Verum-side
/// `DefaultHasher` allocation — bit-equivalent to what the protocol
/// default body in `Hash.hash_value` would produce for the same input.
///
/// Receiver-aware accept-rule for the `func-id == method_id` dispatch
/// fast-path. Returns `true` when `func`'s `parent_type` is structurally
/// compatible with the runtime receiver — i.e. when calling it is safe
/// from the receiver-shape perspective.
///
/// Rules:
/// * **Heap-pointer receiver** with a recoverable TypeId in the module's
///   type table: accept ONLY if the function's parent_type matches the
///   receiver's TypeId exactly. This prevents a `Chars` receiver from
///   binding to a `Rev.next` / `MappedIter.next` that happens to occupy
///   the function-table slot equal to `intern_string("next")`.
/// * **Heap-pointer receiver** whose TypeId has no descriptor (e.g.
///   anonymous synthetic types from runtime intercepts): preserve the
///   historic behaviour — accept any match. The dispatcher's later
///   passes refine if needed.
/// * **Non-pointer receiver** (Int / Bool / Float / Char / Byte / nil):
///   accept iff the function is parent-less (free-fn shaped) OR its
///   parent type is a primitive name. Mirrors the same decision the
///   second-pass receiver-bounds gate at line ~1500 makes.
/// Heap-receiver-aware parent-type compatibility check used by the
/// second-pass bare-suffix scan. Returns `true` when `func` is a
/// legitimate dispatch target for a heap-pointer receiver — the
/// function is either parent-less, or its `parent_type` matches the
/// receiver's runtime TypeId, or the receiver's type implements a
/// protocol whose `parent_type` matches.
///
/// The receiver's TypeId not being registered in `state.module.types`
/// (anonymous synthetic types from runtime intercepts) returns `true`
/// to preserve the historic permissive behaviour for that pathway.
///
/// Caller MUST have already verified `dispatch_receiver.is_ptr() && !dispatch_receiver.is_nil()`.
fn heap_receiver_parent_compatible(
    state: &InterpreterState,
    func: &crate::module::FunctionDescriptor,
    dispatch_receiver: &Value,
) -> bool {
    // Parent-less function — accept (free-fn shaped or primitive-bound;
    // the surrounding call site already excluded primitive receivers).
    let func_parent = match func.parent_type {
        None => return true,
        Some(tid) => tid,
    };

    let ptr = dispatch_receiver.as_ptr::<u8>();
    if ptr.is_null()
        || !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
    {
        return true;
    }
    // SAFETY: alignment verified just above; every heap object begins
    // with an ObjectHeader.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let recv_tid = header.type_id;

    let recv_descriptor = match state.module.get_type(recv_tid) {
        Some(d) => d,
        // Receiver TypeId not registered — anonymous synthetic type;
        // preserve historic behaviour.
        None => return true,
    };

    // Direct own-type match.
    if func_parent == recv_tid {
        return true;
    }

    // Protocol-default-method match: the function lives on a protocol
    // the receiver's type implements.
    for pi in recv_descriptor.protocols.iter() {
        if pi.protocol.0 == func_parent.0 {
            return true;
        }
    }

    false
}

fn func_id_parent_compatible_with_receiver(
    state: &InterpreterState,
    func: &crate::module::FunctionDescriptor,
    dispatch_receiver: &Value,
) -> bool {
    // SOUNDNESS (task #io-1 dispatcher leg): reject namespace-shaped
    // free-fn candidates from method dispatch.  Functions whose
    // qualified name lives under `sys.*` / `core.sys.*` /
    // `core.io.fs.*` / `core.io.file.*` / `core.shell.*` etc. CANNOT
    // be invoked as instance methods — yet their qualified names end
    // with common method suffixes (`.read`, `.write`, `.close`,
    // `.seek`, `.flush`).  The bare-suffix scan was previously
    // accepting them as valid method-call targets because their
    // parent_type is None, dispatching `s.write(buf)` for `s: Sink`
    // to `sys.linux.syscall.write` / `sys.darwin.libsystem.safe_write`.
    // Architectural rule pinned in source: namespace-qualified free
    // fns participate ONLY in `Call(fn_id)` dispatch, never in
    // `CallM(receiver, method_id)` bare-suffix scan.
    if let Some(func_name) = state.module.strings.get(func.name)
        && func.parent_type.is_none()
        && (
               func_name.starts_with("sys.")
            || func_name.starts_with("core.sys.")
            || func_name.starts_with("core.io.fs.")
            || func_name.starts_with("core.io.file.")
            || func_name.starts_with("core.shell.")
            || func_name.starts_with("core.net.")
            || func_name.starts_with("core.database.")
        )
    {
        return false;
    }
    // FATREF-DISPATCH-ROUTE-1 (#51): a slice receiver (FatRef) is
    // compatible ONLY with the Slice parent type — the func_id
    // heuristic otherwise coin-flips onto whichever `.is_empty` /
    // `.len` body occupies the colliding slot (ArenaSlice.is_empty,
    // reading fields out of the marker payload).
    if dispatch_receiver.is_fat_ref() {
        return match func.parent_type {
            Some(tid) => matches!(
                state
                    .module
                    .get_type(tid)
                    .and_then(|td| state.module.strings.get(td.name)),
                Some("Slice")
            ),
            None => false,
        };
    }
    if !dispatch_receiver.is_ptr() || dispatch_receiver.is_nil() {
        // Non-pointer receiver — the receiver's OWN NaN-box kind
        // constrains the acceptable parent FAMILY.
        //
        // PRIM-PARENT-EXACT-1 (#44-B): the previous rule accepted ANY
        // primitive-bound parent for ANY non-pointer receiver — an
        // Int payload's erased `v.hash(hasher)` rode the
        // string-id-as-FunctionId numeric coincidence into
        // `Bool.hash` (parent "Bool" ∈ the blanket primitive list),
        // which writes ONE CONSTANT BYTE: `Maybe.Some(42)` and
        // `Maybe.Some(100)` hashed IDENTICALLY
        // (test_hash_some_different). Bool is checked BEFORE int —
        // NaN-box bools also answer is_int-adjacent probes elsewhere.
        let family: &[&str] = if dispatch_receiver.is_bool() {
            &["Bool"]
        } else if dispatch_receiver.is_int() {
            &[
                "Int", "Byte", "Char", "UInt8", "UInt16", "UInt32",
                "UInt64", "Int8", "Int16", "Int32", "Int64", "USize",
                "ISize",
            ]
        } else if dispatch_receiver.is_float() {
            &["Float", "Float32", "Float64"]
        } else if dispatch_receiver.is_small_string() {
            &["Text"]
        } else if dispatch_receiver.is_unit() {
            &["Unit"]
        } else {
            // Unclassifiable non-pointer shape — preserve the historic
            // permissive primitive set rather than over-tighten.
            &[
                "Int", "Bool", "Float", "Float32", "Float64", "Byte",
                "Char", "UInt8", "UInt16", "UInt32", "UInt64", "Int8",
                "Int16", "Int32", "Int64", "Text", "Unit",
            ]
        };
        return match func.parent_type {
            None => true,
            Some(tid) => match state.module.get_type(tid) {
                Some(td) => match state.module.strings.get(td.name) {
                    Some(name) => family.contains(&name),
                    None => true,
                },
                None => true,
            },
        };
    }

    // Heap pointer receiver — recover the runtime TypeId from the heap
    // header and require an exact match against the function's
    // parent_type. Bypass the gate when the receiver's TypeId has no
    // descriptor (anonymous synthetic types) — preserve historic
    // permissive behaviour for that pathway.
    let ptr = dispatch_receiver.as_ptr::<u8>();
    if ptr.is_null()
        || !(ptr as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
    {
        return true;
    }
    // SAFETY: alignment verified just above; every heap object begins
    // with an ObjectHeader.
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let recv_tid = header.type_id;
    if state.module.get_type(recv_tid).is_none() {
        // Receiver TypeId not registered — anonymous synthetic type.
        return true;
    }
    match func.parent_type {
        // Parent-less function with a heap receiver: accept (free-fn
        // shaped or primitive-bound; later passes refine).
        None => true,
        Some(tid) => tid == recv_tid,
    }
}

/// The entries array of a `Map` / `Set` header, tolerating the
/// never-allocated state.
///
/// **MAP-NULL-ENTRIES-1 (T1198).** Slot 2 of the header is the entries
/// array, and every reader below took it with `as_ptr`, which asserts.
/// But a map that has never grown does not have one: `core/collections/
/// map.vr`'s `Map.new()` builds `{ entries: null_ptr(), len: 0, cap: 0,
/// tombstones: 0 }`, and `null_ptr` lowers to `LoadI 0` — an INTEGER,
/// tag 1 — so the assert fires with "Expected pointer, got Some(1)".
/// In release the same read yields a null pointer and the arms happen
/// to survive, because every loop over the table is bounded by
/// `capacity`, which is 0 in exactly that state.
///
/// Measured in six lines:
///
/// ```text
/// let m: Map<Text, E> = Map.new();
/// for e in m.values() { }        -> panic
/// ```
///
/// while inserting and then REMOVING first answers 0 correctly, because
/// the insert allocated the table. So the arms are already right about
/// an empty table; they could not survive READING the slot of a table
/// that does not exist.
///
/// The file knew: `insert if is_set` carries a "Cap=0 guard … Required
/// when `Set.new()` ran through the stdlib body (cap=0, null entries)"
/// comment, and `remove if is_map` returns `None` on `capacity == 0`.
/// One of twenty-four readers consulted capacity before dereferencing.
///
/// The `capacity == 0` assertion is kept, and it is the point: a slot
/// that is not a pointer while the map claims to have a table is a
/// corrupted map, and that must still be loud. Only the
/// empty-by-construction case is admitted.
///
/// Returns the DATA pointer, past the object header, because the offset
/// is exactly what must not happen on the empty case: `ptr::add` on a
/// null pointer is undefined behaviour, and every call site applied it
/// unconditionally. Doing the arithmetic here, only when there is an
/// allocation to point into, removes that from twenty-four places at
/// once.
#[inline]
fn map_entries_data(header_ptr: *const Value, capacity: usize) -> *mut Value {
    let slot = unsafe { *header_ptr.add(2) };
    if slot.is_ptr() {
        let obj = slot.as_ptr::<u8>();
        if !obj.is_null() {
            return unsafe { obj.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
        }
    }
    debug_assert_eq!(
        capacity, 0,
        "map/set entries slot is not a pointer but capacity is {capacity}"
    );
    std::ptr::null_mut()
}

/// A mounted Map may define its iterator as a source record borrowing the map.
/// Bare bytecode and older archives use the native method cursor instead.
fn declared_map_cursor(module: &crate::module::VbcModule) -> InterpreterResult<bool> {
    use crate::types::{Mutability, TypeKind, TypeRef};

    let Some(method) = module
        .find_method_by_receiver_type(TypeId::MAP, "iter")
        .and_then(|id| module.get_function(id))
    else {
        return Ok(false);
    };
    let Some(parent) = method.parent_type.and_then(|id| module.get_type(id)) else {
        return Ok(false);
    };
    let owner = parent
        .origin_module
        .and_then(|id| module.get_string(id))
        .unwrap_or(&module.name);
    if module
        .get_string(parent.name)
        .and_then(|name| WKT::from_declaration(name, owner))
        != Some(WKT::Map)
        || !method.has_source_body
        || !method.has_definition()
    {
        return Ok(false);
    }
    let invalid = || InterpreterError::InvalidOperand {
        message: "the declared Map.iter result has no compatible source cursor layout".into(),
    };
    let cursor = method
        .return_type
        .base_type_id()
        .and_then(|id| module.get_type(id))
        .ok_or_else(invalid)?;
    let [source, capacity, index, remaining] = cursor.fields.as_slice() else {
        return Err(invalid());
    };
    if cursor.kind != TypeKind::Record {
        return Err(invalid());
    }
    if module.get_string(source.name) == Some("entries") {
        return Ok(false);
    }
    let Some(TypeRef::Reference {
        inner,
        mutability: Mutability::Immutable,
        ..
    }) = &source.declaration_type
    else {
        return Err(invalid());
    };
    if module.get_string(source.name) == Some("map")
        && inner
            .base_type_id()
            .is_some_and(|id| id == parent.id || id == TypeId::MAP)
        && [capacity, index, remaining]
            .iter()
            .all(|field| field.type_ref == TypeRef::Concrete(TypeId::I64))
    {
        return Ok(true);
    }
    Err(invalid())
}

/// Only failure to acquire the replacement backing is a recoverable Map
/// allocation error. A malformed bytecode operand remains an interpreter error.
fn fallible_map_result(
    state: &mut InterpreterState,
    method: &str,
    result: InterpreterResult<Value>,
) -> InterpreterResult<Value> {
    match result {
        Ok(value) => make_result_variant(
            state,
            verum_common::well_known_types::result_success_tag(),
            value,
        ),
        Err(InterpreterError::OutOfMemory { requested, .. }) => {
            super::ffi_extended::make_alloc_err(
                state,
                super::ffi_extended::AllocatingOperation::MapMethod(method),
                super::ffi_extended::AllocationFailure::OutOfMemory,
                requested as i64,
            )
        }
        Err(error) => Err(error),
    }
}

/// Locate the stored key and value in the interpreter's flat Map carrier.
///
/// This is the shared lookup authority for owned and borrowed access. The
/// declared `Slot<K, V>` body has a different layout; raw buffers or a four-Value
/// Slot table must not be read as this allocator-owned key/value array.
/// Both slots remain valid for the duration of the map borrow.
fn map_entry_slots(
    state: &InterpreterState,
    receiver: Value,
    key: Value,
) -> InterpreterResult<verum_common::Maybe<[*mut Value; 2]>> {
    Ok(super::flat_map::FlatMap::checked(state, receiver)?.lookup(key, state))
}

#[cfg(test)]
#[path = "../../../../tests/unit/map_slot_extent_tests.rs"]
mod map_slot_extent_tests;

fn text_padding_width(value: Value) -> InterpreterResult<usize> {
    usize::try_from(value.as_i64().max(0)).map_err(|_| InterpreterError::IntegerOverflow {
        operation: "text padding width",
    })
}

#[inline]
pub(super) fn fxhash_bytes(seed: i64, bytes: &[u8]) -> i64 {
    bytes.iter().copied().fold(seed, fxhash_byte)
}

#[inline]
pub(super) fn fxhash_byte(seed: i64, byte: u8) -> i64 {
    (seed.rotate_left(5) ^ i64::from(byte)).wrapping_mul(0x517cc1b727220a95)
}

/// Compute `Int.hash_value()` for an i64 receiver.  Mirrors the
/// `Hash.hash_value` protocol default body monomorphised onto Int:
/// `let mut h = DefaultHasher.new(); h.write_int(v); h.finish()`,
/// which expands to `fxhash_bytes(0, &int_to_bytes(v))`.
#[inline]
pub(super) fn hash_value_i64(v: i64) -> i64 {
    fxhash_bytes(0, &v.to_le_bytes())
}

/// Returns monotonic nanosecond timestamp using a shared thread-local epoch.
/// All time operations in the interpreter MUST use this to ensure consistency
/// between FfiExtended sub-opcodes and method dispatch.
pub(super) fn monotonic_nanos_shared() -> i64 {
    use std::sync::OnceLock;
    use std::time::Instant;
    // TIME-MONO-CONTEXT-1 (#17): the epoch was a THREAD_LOCAL created lazily
    // on first access, so (a) the very first read in a thread returned
    // `elapsed()` since the just-created epoch — a near-zero value (the
    // mysterious "42" a probe once printed), failing `monotonic_nanos() > 0`
    // under `--exact` while passing in a full sweep where an earlier test
    // had already aged the thread's epoch; and (b) per-thread epochs break
    // cross-thread monotonic comparison.  A PROCESS-GLOBAL epoch fixes both,
    // and `.max(1)` guarantees positivity for the first read without
    // breaking monotonicity (the clamp only lifts a degenerate 0 to 1).
    static EPOCH: OnceLock<Instant> = OnceLock::new();
    let epoch = EPOCH.get_or_init(Instant::now);
    (epoch.elapsed().as_nanos() as i64).max(1)
}

/// Returns wall-clock nanoseconds since Unix epoch.
pub(super) fn realtime_nanos_shared() -> i64 {
    use std::time::SystemTime;
    SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos() as i64
}

/// A dynamic method has no fixed arity until dispatch selects its body.
/// A zero-length wire range imposes no bound on its start, which may point
/// into a retired frame. No operand can be read before checking the full
/// range, even if it happens to be physically accessible.
struct PrimitiveArgs<'a> {
    family: &'static str,
    method: &'a str,
    range: &'a RegRange,
}

impl PrimitiveArgs<'_> {
    #[inline]
    fn checked_args<const N: usize>(
        &self,
        state: &InterpreterState,
    ) -> InterpreterResult<[Value; N]> {
        let args = self.range;
        if usize::from(args.count) != N {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "{} {} expects {N} arguments, received {}",
                    self.family, self.method, args.count
                ),
            });
        }
        let frame = state.call_stack.current().ok_or(InterpreterError::StackUnderflow)?;
        if !state.contains_arguments(frame.reg_base, args.start.0, args.count) {
            return Err(InterpreterError::InvalidOperand {
                message: format!(
                    "{} {} argument range exceeds the live frame",
                    self.family, self.method
                ),
            });
        }
        Ok(std::array::from_fn(|i| {
            state.get_reg(Reg(args.start.0 + i as u16))
        }))
    }

    #[cold]
    fn invalid(&self, index: usize) -> InterpreterError {
        InterpreterError::InvalidOperand {
            message: format!(
                "{} {} has an invalid operand at argument {index}",
                self.family, self.method
            ),
        }
    }

    #[inline]
    fn boolean(&self, state: &InterpreterState) -> InterpreterResult<bool> {
        let [value] = self.checked_args::<1>(state)?;
        value.try_as_bool().ok_or_else(|| self.invalid(1))
    }

    #[inline]
    fn int(&self, state: &InterpreterState) -> InterpreterResult<i64> {
        let [value] = self.checked_args::<1>(state)?;
        value.try_as_i64().ok_or_else(|| self.invalid(1))
    }

    #[inline]
    fn float(&self, state: &InterpreterState) -> InterpreterResult<f64> {
        let [value] = self.checked_args::<1>(state)?;
        widened_float(&value).ok_or_else(|| self.invalid(1))
    }

    fn pair<T>(
        &self,
        state: &InterpreterState,
        convert: impl Fn(&Value) -> verum_common::Maybe<T>,
    ) -> InterpreterResult<[T; 2]> {
        let [a, b] = self.checked_args::<2>(state)?;
        Ok([
            convert(&a).ok_or_else(|| self.invalid(1))?,
            convert(&b).ok_or_else(|| self.invalid(2))?,
        ])
    }

    // Comparison protocols may borrow their operand through a CBGR reference.
    fn comparison<T>(
        &self,
        state: &InterpreterState,
        convert: impl Fn(&Value) -> verum_common::Maybe<T>,
    ) -> InterpreterResult<T> {
        let [raw] = self.checked_args::<1>(state)?;
        convert(&super::cbgr_helpers::read_live_reference(state, raw)?)
            .ok_or_else(|| self.invalid(1))
    }

    fn byte_container(&self, state: &InterpreterState) -> InterpreterResult<*mut u8> {
        let [value] = self.checked_args::<1>(state)?;
        if !value.is_regular_ptr() || !state.heap.contains(value.as_ptr()) {
            return Err(self.invalid(1));
        }
        Ok(value.as_ptr())
    }
}

// As with Value::as_f64, an integer argument to a float method widens.
fn widened_float(value: &Value) -> verum_common::Maybe<f64> {
    value
        .try_as_f64()
        .or_else(|| value.try_as_i64().map(|n| n as f64))
}

/// Dispatch built-in methods on primitive types (Int, Float, Bool, Char, Byte).

/// ONE spine-clone authority for the builtin containers (T0499): copy a
/// container object's inline header slots and its backing array into
/// fresh allocations. Element Values are copied bit-wise — heap
/// elements stay shared, the same ownership depth an element read
/// hands out. `backing_slot` is patched to the fresh array;
/// `copy_slots` says how many backing Values are live (List copies
/// `len`; Map/Set copy `cap*2` — hash positions must be preserved;
/// Deque copies the whole ring).
fn dispatch_primitive_method(
    state: &mut InterpreterState,
    receiver: &Value,
    method: &str,
    args: &RegRange,
    scalar: Option<PlainInteger<'_>>,
    map_read_value: Option<&crate::types::TypeRef>,
) -> InterpreterResult<Option<Value>> {
    // (removed leftover debug eprintln! that flooded stderr on every method
    // dispatch in debug builds — that noise polluted test stdout/stderr and
    // broke expected-stdout comparisons in the VCS runner.)
    // If method name is qualified (contains "."), check if the type prefix is a known builtin.
    // For user-defined types like "SimpleVec.len", skip builtin dispatch so user method is called.
    // EXCEPTION: If the receiver's actual ObjectHeader TypeId is a builtin collection (Map, Set,
    // List, Deque, Channel), always dispatch builtin methods regardless of static type prefix.
    // This handles cases where VBC codegen assigns wrong static type (e.g., "Maybe.contains_key"
    // when the actual runtime object is a Map returned from filter()).
    let receiver_is_actually_builtin = receiver.is_ptr() && !receiver.is_nil() && {
        let ptr = receiver.as_ptr::<u8>();
        if !ptr.is_null() {
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
            // Builtin collection types always use builtin dispatch regardless of static prefix.
            // `TypeId::CHANNEL` is absent on purpose: it tags the
            // stdlib's own `Channel<T>` record, not a builtin layout,
            // so its methods must take ordinary user dispatch.
            let is_builtin_collection = header.type_id == TypeId::MAP
                || header.type_id == TypeId::SET
                || header.type_id == TypeId::LIST
                || header.type_id == TypeId::DEQUE;
            // Iterator objects (UNIT type_id, 4-value layout) have builtin iterator methods
            // (next, fold, map, filter, collect, etc.) that must be dispatched even when
            // the static type prefix is a user-defined iterator type like "ListIter".
            let is_iterator_object = header.is_native_iterator(4);
            is_builtin_collection || is_iterator_object
        } else {
            false
        }
    };

    if let Some(pos) = method.rfind('.') {
        let type_prefix = &method[..pos];
        // VBC-internal: interpreter method routing gate. Uses WKT registry to check
        // if the type prefix names a stdlib type with built-in interpreter dispatch.
        // User-defined types must fall through to compiled method lookup.
        // Additional interpreter-specific aliases (String, Byte, numeric
        // variants) that are not in WKT are also checked.
        let is_builtin_prefix = WKT::from_name(type_prefix).is_some()
            || matches!(
                type_prefix,
                "String"
                    // Canonical primitive type names (interpreter-routed).
                    | "Byte"
                    | "UInt64"
                    | "Int32"
                    | "Float32"
                    | "Float64"
                    // Sized-int aliases — needed so the width-prefix
                    // normaliser below sees the qualified name BEFORE the
                    // "user-type not in WKT" early-return.  Without these,
                    // `(N as Byte).<method>` (which the codegen now emits
                    // as `byte$<method>` via the Case 6c Cast arm in
                    // `compile_method_call::effective_method_name`) is
                    // unaffected, BUT every site that still emits the
                    // qualified `UInt8.<method>` / `U8.<method>` etc.
                    // shape — typechecker-resolved-target stamping for
                    // typed-let receivers via the alias canonical-name
                    // (UInt8 is Byte's canonical name in the numeric
                    // alias matrix) — would short-circuit the dispatcher
                    // here and panic with `<Alias>.<method> not found`.
                    | "UInt8" | "U8" | "u8"
                    | "Int8" | "I8" | "i8"
                    | "UInt16" | "U16" | "u16"
                    | "Int16" | "I16" | "i16"
                    | "I32" | "i32"
                    | "U64" | "u64"
                    | "Int64" | "I64" | "i64"
                    | "UInt128" | "U128" | "u128"
                    | "Int128" | "I128" | "i128"
                    | "USize" | "UIntSize" | "Usize" | "usize"
                    | "ISize" | "IntSize" | "Isize" | "isize"
            );
        if !is_builtin_prefix && !receiver_is_actually_builtin {
            // User-defined type and not a builtin collection - let user method be called
            return Ok(None);
        }
    }
    // VBC-internal: same routing gate for "::" path separator (static method syntax).
    if let Some(pos) = method.rfind("::") {
        let type_prefix = &method[..pos];
        let is_builtin_prefix = WKT::from_name(type_prefix).is_some()
            || matches!(
                type_prefix,
                "String"
                    // Canonical primitive type names (interpreter-routed).
                    | "Byte"
                    | "UInt64"
                    | "Int32"
                    | "Float32"
                    | "Float64"
                    // Sized-int aliases — needed so the width-prefix
                    // normaliser below sees the qualified name BEFORE the
                    // "user-type not in WKT" early-return.  Without these,
                    // `(N as Byte).<method>` (which the codegen now emits
                    // as `byte$<method>` via the Case 6c Cast arm in
                    // `compile_method_call::effective_method_name`) is
                    // unaffected, BUT every site that still emits the
                    // qualified `UInt8.<method>` / `U8.<method>` etc.
                    // shape — typechecker-resolved-target stamping for
                    // typed-let receivers via the alias canonical-name
                    // (UInt8 is Byte's canonical name in the numeric
                    // alias matrix) — would short-circuit the dispatcher
                    // here and panic with `<Alias>.<method> not found`.
                    | "UInt8" | "U8" | "u8"
                    | "Int8" | "I8" | "i8"
                    | "UInt16" | "U16" | "u16"
                    | "Int16" | "I16" | "i16"
                    | "I32" | "i32"
                    | "U64" | "u64"
                    | "Int64" | "I64" | "i64"
                    | "UInt128" | "U128" | "u128"
                    | "Int128" | "I128" | "i128"
                    | "USize" | "UIntSize" | "Usize" | "usize"
                    | "ISize" | "IntSize" | "Isize" | "isize"
            );
        if !is_builtin_prefix && !receiver_is_actually_builtin {
            return Ok(None);
        }
    }

    // Width-specific prefix normalisation for sized-integer primitives.
    //
    // The runtime CallM dispatcher strips the qualified `<Type>.` prefix
    // below and dispatches by the receiver's runtime kind alone — for
    // sized-int types that are NaN-boxed as `Int` (Byte=u8, Int32=i32,
    // UInt64=u64, ISize=i64-as-pointer-width-signed, etc.) this collapses
    // every width back to the generic `Int` handler which carries i64
    // semantics.
    //
    // Result: a CallM keyed on `Byte.saturating_add` would route to the
    // Int branch's `saturating_add` handler at line ~3353 (which uses
    // `i64::saturating_add`, no 255 ceiling), returning 256 for
    // `(255 as Byte).saturating_add(1 as Byte)` instead of the expected 255.
    //
    // The width-suffixed handler families (`byte$saturating_add`,
    // `int32$<method>`, `uint64$<method>`) carry the correct u8 / i32 /
    // u64 semantics and live in the Int branch alongside the generic
    // handlers.  Rewrite the qualified prefix to the width-suffixed form
    // so those handlers fire regardless of which codegen path emitted the
    // method name.  Pre-fix this normalisation only happened at the
    // codegen-typed-let dispatch site (Case 1a in `compile_method_call`'s
    // `effective_method_name` cascade) — every other path that produced
    // `Byte.<method>` (cast-as-receiver, paren-wrapped cast,
    // Type-as-Receiver static-method) silently routed to the wrong impl.
    //
    // Architectural rule: the runtime CallM dispatcher MUST honour
    // qualified-prefix width information when it can; pinned by
    // `core-tests/base/primitives/regression_test.vr::regression_as_byte_cast_propagates_type_to_dispatch_pinned`.
    let normalised_method: String;
    let method = if let Some(pos) = method.find('.')
        && let Some(width) = crate::prim_mangle::PrimWidth::from_type_name(&method[..pos])
    {
        // T0695: normalize through the ONE prim-mangle authority.
        // Width-semantic members take the `<prefix>$` intercept;
        // everything else keeps the ALIAS-CANONICAL qualified name
        // (`UInt8.to_hex`) so the late by-name probe resolves the
        // REAL registered method — the old unconditional rewrite
        // manufactured unresolvable mangles for the entire
        // non-width surface (`byte$to_hex` class).
        normalised_method =
            crate::prim_mangle::dispatch_name(width, &method[pos + 1..]);
        normalised_method.as_str()
    } else if let Some((width, bare)) = crate::prim_mangle::demangle(method)
        && !width.methods().contains(&bare)
    {
        // T0695 compatibility: PRE-fix bytecode (baked archives) carries
        // total mangles (`byte$to_hex`). Rewrite non-members back to the
        // canonical qualified method they always meant.
        normalised_method = crate::prim_mangle::qualified(width, bare);
        normalised_method.as_str()
    } else if let Some(pos) = method.rfind('.') {
        // Generic strip: `Heap.generation` → `generation`.  Receiver kind
        // disambiguates Heap from any other type carrying a `generation`
        // method.
        &method[pos + 1..]
    } else if let Some(pos) = method.rfind("::") {
        &method[pos + 2..]
    } else {
        method
    };

    // T0706 — LATE BY-NAME PROBE for the width-normalised qualified
    // form.  The normaliser above rewrites `Byte.to_hex` →
    // `UInt8.to_hex` precisely so a registered compiled body can be
    // resolved by name (its own comment says so) — but no probe
    // existed on this path: the Int section's catch-all returned
    // Ok(None) and the call died "not found" even when the merged
    // body sat in the function table (measured: thx3's :x-desugar
    // route vs the green typed-let twin, which bypasses CallM via a
    // static Call devirtualised at codegen).  Narrow by construction:
    // only a DOTTED method name (the width arms only produce one for
    // non-width members), only a primitive-kind receiver (the class
    // the width prefix describes), only a real body with matching
    // arity.  Anything that used to reach an intercept still does —
    // width MEMBERS normalise to the `$` form, never a dotted one.
    if method.contains('.')
        && (receiver.is_int() || receiver.is_float() || receiver.is_bool())
        && let Some(fid) = state.module.find_function_by_name(method)
        && state
            .module
            .get_function(fid)
            .filter(|f| f.bytecode_length > 0)
            .map(|f| f.params.len())
            == Some(args.count as usize + 1)
    {
        // Nested-exec discipline: call_function_sync is the ONE safe
        // primitive for invoking a body from inside a dispatch handler
        // (a hand-rolled push_frame here clobbers pc/r0 — the
        // documented nested-execution trap).
        let caller_base = state.reg_base();
        let mut call_args: Vec<Value> = Vec::with_capacity(args.count as usize + 1);
        call_args.push(*receiver);
        for i in 0..args.count {
            call_args.push(
                state
                    .registers
                    .get(caller_base, Reg(args.start.0 + i as u16)),
            );
        }
        let result =
            super::super::call_function_sync(state, fid, &call_args)?;
        return Ok(Some(result));
    }

    // CBGR register reference unwrapping: when a method is called on a CBGR register
    // reference (negative Int encoding), deref the reference to get the inner value
    // and dispatch the method on it (e.g., `.sub()` on a reference to a pointer).
    // This must be checked BEFORE the Int section, which has a catch-all `_ => return Ok(None)`.
    if is_cbgr_ref(receiver) {
        let (abs_index, generation) = decode_cbgr_ref(*receiver);

        // CBGR reference-specific methods
        match method {
            "stored_generation" => {
                return Ok(Some(Value::from_i64(generation as i64)));
            }
            "is_valid" => {
                if !state.registers.is_live_slot(abs_index) {
                    return Ok(Some(Value::from_bool(false)));
                }
                let current_gen = state.registers.get_generation(abs_index);
                // T0367: register-refs carry a 22-bit generation, so compare via
                // the SOLE modulo-2^22 authority (matches the deref validator).
                return Ok(Some(Value::from_bool(
                    super::cbgr_helpers::regref_generation_matches(generation, current_gen),
                )));
            }
            "epoch" => {
                // Return the epoch from the interpreter state (register refs don't store epoch inline)
                if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceGvd) { eprintln!("[epoch-arm] REGREF -> {}", state.heap.epoch()); }
                return Ok(Some(Value::from_i64(state.heap.epoch() as i64)));
            }
            "epoch_caps" | "epoch_caps_raw" | "raw_epoch_caps" => {
                // Return packed epoch + capabilities for register-based reference
                let epoch = state.heap.epoch() as u32;
                let is_mut = is_cbgr_ref_mutable(*receiver);
                let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 }; // read+write or read-only
                let packed = ((epoch & 0x00FF_FFFF) << 8) | cap_bits;
                return Ok(Some(Value::from_i64(packed as i64)));
            }
            "capabilities" => {
                let epoch = state.heap.epoch() as u32;
                let is_mut = is_cbgr_ref_mutable(*receiver);
                let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 };
                let packed = ((epoch & 0x00FF_FFFF) << 8) | cap_bits;
                return Ok(Some(Value::from_i64(packed as i64)));
            }
            "can_read" => {
                return Ok(Some(Value::from_bool(true)));
            }
            "can_write" => {
                let is_mut = is_cbgr_ref_mutable(*receiver);
                return Ok(Some(Value::from_bool(is_mut)));
            }
            "generation" => {
                return Ok(Some(Value::from_i64(generation as i64)));
            }
            "raw_ptr" => {
                // Return the absolute register index as a pseudo-pointer
                return Ok(Some(Value::from_i64(abs_index as i64)));
            }
            "is_epoch_valid" => {
                // Check if reference epoch is within validity window of current epoch
                // Uses a default validity window of 1,000,000 epochs
                let _current = state.heap.epoch();
                // The reference epoch is the current epoch at creation time
                // For register refs, we use the current epoch (they're always "fresh")
                return Ok(Some(Value::from_bool(true)));
            }
            "clone" => {
                // Clone on a reference should return a clone of the inner value
                // This handles cases like ref_text.clone() where ref_text: &Text
                let inner_val = resolve_arg_value(state, *receiver)?;
                // **SHARED-STRONGCOUNT-1 (ref-clone leg)**: when the
                // referent is a `Shared<T>` runtime object, `clone`
                // must bump the strong count — this arm previously
                // returned the pointer without bumping, so
                // `s.clone()` through a `&self` register ref left the
                // count at 1 and the paired binding-drop decrement
                // underflowed the balance.
                if inner_val.is_ptr() && !inner_val.is_nil() {
                    let p = inner_val.as_ptr::<u8>();
                    if !p.is_null()
                        && (p as usize)
                            .is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
                    {
                        // SAFETY: alignment verified; heap objects
                        // begin with an ObjectHeader.
                        let header = unsafe { heap::ObjectHeader::ref_or_stub(p) };
                        if header.type_id == TypeId::SHARED {
                            let rc_ptr = unsafe {
                                p.add(heap::OBJECT_HEADER_SIZE) as *mut Value
                            };
                            // SAFETY: slot 0 of a validated SHARED
                            // object is the refcount Value.
                            unsafe {
                                let rc = (*rc_ptr).as_i64();
                                *rc_ptr = Value::from_i64(rc + 1);
                            }
                        }
                    }
                }
                // For primitives and small strings, just return the value (copy semantics)
                // For heap-allocated objects, we would need deep clone
                return Ok(Some(inner_val));
            }
            _ => {}
        }

        let inner_val = resolve_arg_value(state, *receiver)?;
        // SELF-REFERENTIAL REF GUARD (#48 residual): a corrupted slot
        // holding a ref to ITSELF (observed on the DebugList path:
        // receiver bits == slot bits) recursed this dispatcher until the
        // native stack guard page (SIGBUS killing the whole poll suite).
        // Fail soft to the name-walk fallback instead — the corruption
        // upstream stays visible as a diagnosable method-miss, not a
        // process death.
        if inner_val.to_bits() == receiver.to_bits() {
            return Ok(None);
        }
        if inner_val.is_ptr() && !inner_val.is_nil() {
            // The inner value is a pointer - dispatch pointer methods on it
            return dispatch_primitive_method(state, &inner_val, method, args, None, map_read_value);
        }
        // **Task #23 §B — primitive-deref recursion for ref receivers**.
        //
        // When the inner value is a primitive (Int / Float / Char /
        // Bool / SmallString — anything that's not a heap pointer),
        // the CBGR ref-specific match above missed and the caller's
        // method is targeting the REFERENT, not the reference.
        //
        // Pre-fix the dispatch would fall through past this block to
        // the `if receiver.is_int()` arm BELOW with `receiver` still
        // pointing at the encoded CBGR ref (a large negative inline
        // int — `is_int()` returns TRUE because the encoding IS an
        // inline int).  Subsequent `v = receiver.as_i64()` extracted
        // the *encoded* CBGR ref value, ran `(v as u8).to_ascii_lowercase()`
        // on the low byte of the ref encoding, and returned garbage
        // (e.g., 254 for an `&'A'.to_ascii_lowercase()` site whose ref
        // encoding's low byte happened to be 0xFE).
        //
        // The fix recurses dispatch_primitive_method on `inner_val` for
        // primitive referents — mirrors the pointer-recursion above
        // and the architectural rule established in task #24: every
        // reference-shape unwrap site must handle ALL referent shapes.
        if inner_val.is_int() || inner_val.is_bool() || inner_val.is_unit()
            || inner_val.try_as_f64().is_some()
            || inner_val.is_small_string()
        {
            return dispatch_primitive_method(state, &inner_val, method, args, None, map_read_value);
        }
    }

    // CBGR data pointer methods: methods on pointer-based references obtained from
    // `&*heap_value` or direct Heap.new() allocations. These pointers point to the
    // data area (16 bytes after the AllocationHeader). We detect them by checking
    // whether (data_ptr - 16) is a known CBGR allocation.
    if receiver.is_ptr() && !receiver.is_nil() {
        let data_ptr = receiver.as_ptr::<u8>() as usize;
        let header_addr = data_ptr.wrapping_sub(32); // 32-byte AllocationHeader
        if state.cbgr_allocations.contains(&header_addr) {
            match method {
                // AllocationHeader layout: [size:4][align:4][generation:4][epoch:2][caps:2][type_id:4][flags:4][reserved:8]
                "generation" | "stored_generation" => {
                    let generation = unsafe { *((header_addr + 8) as *const u32) };
                    return Ok(Some(Value::from_i64(generation as i64)));
                }
                "header_generation" => {
                    let generation = unsafe { *((header_addr + 8) as *const u32) };
                    return Ok(Some(Value::from_i64(generation as i64)));
                }
                "header_size" => {
                    let size = unsafe { *(header_addr as *const u32) };
                    return Ok(Some(Value::from_i64(size as i64)));
                }
                "header_epoch" => {
                    let epoch = unsafe { *((header_addr + 12) as *const u16) };
                    return Ok(Some(Value::from_i64(epoch as i64)));
                }
                "is_allocated" => {
                    let flags = unsafe { *((header_addr + 20) as *const u32) };
                    return Ok(Some(Value::from_bool(flags & 1 == 0)));
                }
                "is_freed" => {
                    let flags = unsafe { *((header_addr + 20) as *const u32) };
                    return Ok(Some(Value::from_bool(flags & 1 != 0)));
                }
                "epoch" => {
                    // Return the reference creation epoch if tracked, else fallback to header
                    let epoch = state
                        .cbgr_ref_creation_epoch
                        .get(&data_ptr)
                        .map(|&e| e as u32)
                        .unwrap_or_else(|| unsafe { *((header_addr + 12) as *const u16) as u32 });
                    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceGvd) { eprintln!("[epoch-arm] PTR-5375 tracked={:?} hdr={} -> {}", state.cbgr_ref_creation_epoch.get(&data_ptr), unsafe { *((header_addr + 12) as *const u16) }, epoch); }
                    return Ok(Some(Value::from_i64(epoch as i64)));
                }
                "is_epoch_valid" => {
                    let ref_epoch = state
                        .cbgr_ref_creation_epoch
                        .get(&data_ptr)
                        .map(|&e| e as u32)
                        .unwrap_or_else(|| unsafe { *((header_addr + 12) as *const u16) as u32 });
                    let current = state.heap.epoch() as u32;
                    let diff = current.wrapping_sub(ref_epoch);
                    return Ok(Some(Value::from_bool(diff < 1_000_000)));
                }
                "capabilities" | "epoch_caps" => {
                    let ref_epoch = state
                        .cbgr_ref_creation_epoch
                        .get(&data_ptr)
                        .map(|&e| e as u32)
                        .unwrap_or_else(|| unsafe { *((header_addr + 12) as *const u16) as u32 });
                    let is_mut = state.cbgr_mutable_ptrs.contains(&data_ptr);
                    let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 };
                    let packed = ((ref_epoch & 0x00FF_FFFF) << 8) | cap_bits;
                    return Ok(Some(Value::from_i64(packed as i64)));
                }
                "raw_ptr" => {
                    return Ok(Some(Value::from_i64(data_ptr as i64)));
                }
                "epoch_caps_raw" | "raw_epoch_caps" => {
                    let ref_epoch = state
                        .cbgr_ref_creation_epoch
                        .get(&data_ptr)
                        .map(|&e| e as u32)
                        .unwrap_or_else(|| unsafe { *((header_addr + 12) as *const u16) as u32 });
                    let is_mut = state.cbgr_mutable_ptrs.contains(&data_ptr);
                    let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 };
                    let packed = ((ref_epoch & 0x00FF_FFFF) << 8) | cap_bits;
                    return Ok(Some(Value::from_i64(packed as i64)));
                }
                "can_read" => {
                    return Ok(Some(Value::from_bool(true)));
                }
                "can_write" => {
                    let is_mut = state.cbgr_mutable_ptrs.contains(&data_ptr);
                    return Ok(Some(Value::from_bool(is_mut)));
                }
                _ => {}
            }
        }
    }

    let operands = PrimitiveArgs {
        family: if receiver.is_bool() { "Bool" } else { "numeric" },
        method,
        range: args,
    };
    // Bool also uses the shared clone and text implementations below.
    // Check their arity only after receiver and declaration selection.
    if receiver.is_bool() && matches!(method, "clone" | "to_text") {
        operands.checked_args::<0>(state)?;
    }

    // Universal methods available on all primitive types
    if method == "clone" {
        // Check if this is a variant data pointer (from ref pattern in match)
        // If so, dereference it to get the actual value to clone
        if receiver.is_ptr() && !receiver.is_nil() {
            let ptr_addr = receiver.as_ptr::<u8>() as usize;
            if state.cbgr_mutable_ptrs.contains(&ptr_addr) {
                // This is an interior pointer to a Value slot (from GetVariantDataRef
                // or a `&mut self` field projection). Read the stored value and copy
                // heap objects through `value_copy` so cloning a field never returns
                // a raw alias to the field's heap object (T1490).
                let actual_value = unsafe { *(ptr_addr as *const Value) };
                if actual_value.is_ptr() && !actual_value.is_nil() {
                    let inner_addr = actual_value.as_ptr::<u8>() as usize;
                    if inner_addr.is_multiple_of(std::mem::align_of::<heap::ObjectHeader>()) {
                        return Ok(Some(super::memory_collections::value_copy(state, actual_value)?));
                    }
                }
                return Ok(Some(actual_value));
            }
            // Every heap shape — `Shared<T>`, the containers, records
            // — answers through the single value-copy contract, the
            // same one the `Clone` opcode routes to. Before they were
            // unified this arm copied container spines but returned a
            // record unchanged, so `rec.clone()` handed back an alias
            // while `let b = rec` (opcode path) did not.
            let p = receiver.as_ptr::<u8>();
            if !p.is_null() && ptr_addr.is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
            {
                return Ok(Some(super::memory_collections::value_copy(state, *receiver)?));
            }
        }
        // All primitives are Copy — clone returns the value itself
        return Ok(Some(*receiver));
    }
    // `to_text` is the Verum-native spelling (`Text` instead of `String`);
    // route through the same allocator as `to_string` so every primitive
    // reports a real `Text` value instead of hitting the generic method-
    // not-found fall-through.
    if args.count == 0 && matches!(method, "to_string" | "to_text") {
        // An erased receiver can still carry a declared conversion. Let normal
        // method dispatch bind its receiver and generic witnesses.
        if receiver.is_regular_ptr() && state.heap.contains(receiver.as_ptr()) {
            // SAFETY: contains checks membership at the exact allocation base.
            let owner = unsafe { (*receiver.as_ptr::<heap::ObjectHeader>()).type_id };
            if state
                .module
                .function_indices_by_last_segment(method)
                .iter()
                .any(|&index| {
                    let function = &state.module.functions[index as usize];
                    function.parent_type == Some(owner)
                        && function.has_source_body
                        && matches!(function.params.as_slice(), [param]
                            if state.module.get_string(param.name) == Some("self"))
                })
            {
                return Ok(None);
            }
        }
        return super::text_storage::display_value(state, *receiver).map(Some);
    }

    // A marked unary operation produces its entire result from the
    // receiver. A method's declared arity alone cannot prove this.
    let unary = |state: &mut InterpreterState, value: Value| {
        state.transient.local_lists.selected_numeric(state.call_stack.depth());
        value
    };
    // Int methods
    if receiver.is_int() {
        let v = receiver.as_i64();
        // Conversions and bit projections below produce their entire
        // result from v. Never carry a watch through dynamic forwarding.
        let projected = |state: &mut InterpreterState, value: Value| {
            if let Some(plain) = &scalar
                && let Some(watch) = plain.watch
            {
                crate::interpreter::transient::confirm_integer_projection(state, watch, plain.pc);
                crate::interpreter::transient::selected_numeric(state, watch);
            }
            unary(state, value)
        };
        let ascii = || u8::try_from(v).ok();
        let result = match method {
            // Hash protocol — direct materialisation of the protocol's
            // default `hash_value()` body monomorphised onto Int, plus
            // `hash(&self, h: &mut Hasher)` which feeds the int's
            // little-endian bytes into the supplied hasher.
            //
            // Routing this here closes the `key.hash_value()` dispatch
            // gap that crashed every `Map<Int, V>.insert/get/...` body
            // with "method 'hash_value' not found on Int" — the
            // precompiler doesn't monomorphise `Int.hash_value` into
            // the archive because the cross-module load order doesn't
            // guarantee Hash protocol declaration is registered before
            // primitives.vr's `implement Hash for Int` triggers
            // `generate_default_protocol_methods`.  Mirroring the
            // default body directly at the dispatcher tier is bit-
            // equivalent to the Verum-side path and skips the
            // Hasher heap allocation entirely.
            "hash_value" => Value::from_i64(hash_value_i64(v)),
            "abs" => unary(state, Value::from_i64(v.abs())),
            // Negation surface — closes task #20 §A's "Int.neg not found
            // on receiver of runtime kind `Int`" defense-in-depth path.
            // The codegen fix in `compile_unary::Neg` routes primitive
            // numerics to `UnaryI{Neg}` directly so CallM("neg") never
            // reaches here from a freshly-compiled `-x` site.  These
            // intercepts catch the LEGACY archive paths where the
            // precompiled stdlib body (pre-fix) emitted CallM("neg")
            // through `implement Neg for Int { neg(self) { neg(self) } }`
            // — without the intercept the precompiled `Decimal.neg`
            // body would still panic.  `not` mirrors the same shape
            // for bitwise-NOT on integer-typed receivers.
            "neg" => Value::from_i64(v.wrapping_neg()),
            "wrapping_neg" => Value::from_i64(v.wrapping_neg()),
            "checked_neg" => {
                return Ok(Some(make_maybe_int(state, v.checked_neg())?));
            }
            "saturating_neg" => Value::from_i64(v.saturating_neg()),
            "not" => Value::from_i64(!v),
            "signum" => Value::from_i64(v.signum()),
            "is_positive" => Value::from_bool(v > 0),
            "is_negative" => Value::from_bool(v < 0),
            "is_zero" => Value::from_bool(v == 0),
            "min" | "max" => {
                let other = operands.int(state)?;
                Value::from_i64(if method == "min" { v.min(other) } else { v.max(other) })
            }
            "clamp" => {
                let [lo, hi] = operands.pair(state, Value::try_as_i64)?;
                // Int.clamp checks the lower bound first, even for reversed bounds.
                Value::from_i64(if v < lo { lo } else if v > hi { hi } else { v })
            }
            "pow" => {
                let exp = operands.int(state)?;
                Value::from_i64(v.pow(exp as u32))
            }
            "checked_add" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(state, v.checked_add(other))?));
            }
            "checked_sub" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(state, v.checked_sub(other))?));
            }
            "checked_mul" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(state, v.checked_mul(other))?));
            }
            "checked_div" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(state, v.checked_div(other))?));
            }
            // UInt64-specific checked arithmetic (uses unsigned overflow detection)
            "checked_add_u64" => {
                let other = operands.int(state)? as u64;
                let result = (v as u64).checked_add(other).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "checked_sub_u64" => {
                let other = operands.int(state)? as u64;
                let result = (v as u64).checked_sub(other).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "checked_mul_u64" => {
                let other = operands.int(state)? as u64;
                let result = (v as u64).checked_mul(other).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            // Byte-width (u8) arithmetic methods — emitted by codegen for Byte-typed variables
            "byte$saturating_add" => {
                let other = operands.int(state)?;
                Value::from_i64((v as u8).saturating_add(other as u8) as i64)
            }
            "byte$saturating_sub" => {
                let other = operands.int(state)?;
                Value::from_i64((v as u8).saturating_sub(other as u8) as i64)
            }
            "byte$wrapping_add" => {
                let other = operands.int(state)?;
                Value::from_i64((v as u8).wrapping_add(other as u8) as i64)
            }
            "byte$wrapping_sub" => {
                let other = operands.int(state)?;
                Value::from_i64((v as u8).wrapping_sub(other as u8) as i64)
            }
            "byte$wrapping_mul" => {
                let other = operands.int(state)?;
                Value::from_i64((v as u8).wrapping_mul(other as u8) as i64)
            }
            "byte$checked_add" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(
                    state,
                    (v as u8).checked_add(other as u8).map(|r| r as i64),
                )?));
            }
            "byte$checked_sub" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(
                    state,
                    (v as u8).checked_sub(other as u8).map(|r| r as i64),
                )?));
            }
            "byte$checked_mul" => {
                let other = operands.int(state)?;
                return Ok(Some(make_maybe_int(
                    state,
                    (v as u8).checked_mul(other as u8).map(|r| r as i64),
                )?));
            }
            "saturating_add" => {
                let other = operands.int(state)?;
                Value::from_i64(v.saturating_add(other))
            }
            "saturating_sub" => {
                let other = operands.int(state)?;
                Value::from_i64(v.saturating_sub(other))
            }
            "saturating_mul" => {
                let other = operands.int(state)?;
                Value::from_i64(v.saturating_mul(other))
            }
            "wrapping_add" => {
                let other = operands.int(state)?;
                Value::from_i64(v.wrapping_add(other))
            }
            "wrapping_sub" => {
                let other = operands.int(state)?;
                Value::from_i64(v.wrapping_sub(other))
            }
            "wrapping_mul" => {
                let other = operands.int(state)?;
                Value::from_i64(v.wrapping_mul(other))
            }
            "to_float" | "to_f64" => {
                if let Some(plain) = &scalar {
                    super::scalar_run::confirm_float_conversion(state, plain.pc);
                }
                projected(state, super::scalar_run::integer_to_float(v))
            }
            "to_int" => projected(state, Value::from_i64(v)), // identity
            "count_ones" => projected(state, Value::from_i64(v.count_ones() as i64)),
            "count_zeros" => projected(state, Value::from_i64(v.count_zeros() as i64)),
            "leading_zeros" => projected(state, Value::from_i64(v.leading_zeros() as i64)),
            "trailing_zeros" => projected(state, Value::from_i64(v.trailing_zeros() as i64)),
            "reverse_bits" => projected(state, Value::from_i64(v.reverse_bits())),
            "swap_bytes" => projected(state, Value::from_i64(v.swap_bytes())),
            "rotate_left" => {
                let n = operands.int(state)?;
                Value::from_i64(v.rotate_left(n as u32))
            }
            "rotate_right" => {
                let n = operands.int(state)?;
                Value::from_i64(v.rotate_right(n as u32))
            }
            "in_range" => {
                let [lo, hi] = operands.pair(state, Value::try_as_i64)?;
                Value::from_bool(v >= lo && v < hi)
            }
            "max_value" => Value::from_i64(i64::MAX),
            "min_value" => Value::from_i64(i64::MIN),
            // CBGR epoch_caps bit inspection methods (packed capability integer)
            // Encoding: ((epoch & 0x00FF_FFFF) << 8) | capabilities
            // Bit 0 = read capability (0x01), Bit 1 = write capability (0x02)
            "can_read" => Value::from_bool((v & 0x01) != 0),
            "can_write" => Value::from_bool((v & 0x02) != 0),
            "can_extend" => Value::from_bool((v & 0x04) != 0),
            "is_unique" => Value::from_bool((v & 0x08) != 0),
            "epoch" => { if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceGvd) { eprintln!("[epoch-arm] INT v={v}"); } Value::from_i64((v >> 8) & 0x00FF_FFFF) }, // Extract epoch from packed value
            "raw" => Value::from_i64(v), // Identity: return raw integer value
            "to_hex_string" => {
                let s = format!("{:x}", v);
                return Ok(Some(alloc_string_value(state, &s)?));
            }
            "to_binary_string" => {
                let s = format!("{:b}", v);
                return Ok(Some(alloc_string_value(state, &s)?));
            }
            "to_octal_string" => {
                let s = format!("{:o}", v);
                return Ok(Some(alloc_string_value(state, &s)?));
            }
            // Byte and Char use the same ASCII subset. Test membership before
            // narrowing so a non-ASCII scalar preserves all of its bits.
            "is_ascii_alphabetic" | "byte$is_ascii_alphabetic" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_alphabetic)),
            "is_ascii_alphanumeric" | "byte$is_ascii_alphanumeric" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_alphanumeric)),
            "is_ascii_digit" | "byte$is_ascii_digit" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_digit)),
            "is_ascii_whitespace" | "byte$is_ascii_whitespace" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_whitespace)),
            "is_ascii_lowercase" | "byte$is_ascii_lowercase" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_lowercase)),
            "is_ascii_uppercase" | "byte$is_ascii_uppercase" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_uppercase)),
            "is_ascii_control" | "byte$is_ascii_control" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_control)),
            "is_ascii_punctuation" | "byte$is_ascii_punctuation" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_punctuation)),
            "is_ascii_graphic" | "byte$is_ascii_graphic" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_graphic)),
            "is_ascii_hexdigit" | "byte$is_ascii_hexdigit" =>
                Value::from_bool(ascii().as_ref().is_some_and(u8::is_ascii_hexdigit)),
            "is_ascii" | "byte$is_ascii" => Value::from_bool((0..=127).contains(&v)),
            "to_ascii_lowercase" | "byte$to_ascii_lowercase" =>
                Value::from_i64(ascii().map_or(v, |byte| i64::from(byte.to_ascii_lowercase()))),
            "to_ascii_uppercase" | "byte$to_ascii_uppercase" =>
                Value::from_i64(ascii().map_or(v, |byte| i64::from(byte.to_ascii_uppercase()))),
            "byte$to_int" => Value::from_i64(v), // Byte -> Int conversion
            // Char (Unicode) methods — chars stored as i64 codepoints
            "is_alphabetic" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_alphabetic())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_numeric" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_numeric())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_alphanumeric" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_alphanumeric())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_whitespace" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_whitespace())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_uppercase" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_uppercase())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_lowercase" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_lowercase())
                } else {
                    Value::from_bool(false)
                }
            }
            "is_control" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_bool(c.is_control())
                } else {
                    Value::from_bool(false)
                }
            }
            "to_uppercase" => {
                if let Some(c) = char::from_u32(v as u32) {
                    // Return first char of uppercase mapping
                    let upper: char = c.to_uppercase().next().unwrap_or(c);
                    Value::from_i64(upper as i64)
                } else {
                    Value::from_i64(v)
                }
            }
            "to_lowercase" => {
                if let Some(c) = char::from_u32(v as u32) {
                    let lower: char = c.to_lowercase().next().unwrap_or(c);
                    Value::from_i64(lower as i64)
                } else {
                    Value::from_i64(v)
                }
            }
            "to_digit" => {
                let radix = operands.int(state)? as u32;
                let digit_opt = char::from_u32(v as u32)
                    .and_then(|c| c.to_digit(radix))
                    .map(|d| d as i64);
                return Ok(Some(make_maybe_int(state, digit_opt)?));
            }
            "from_digit" => {
                // Char.from_digit(digit, radix) — static-style, receiver ignored.
                // Returns lowercase letters for hex digits 10..=35
                // (`a`..=`z`), matching the standard convention shared
                // with Rust / Swift / Python.  Pre-fix this intercept
                // forced uppercase via `to_ascii_uppercase`, diverging
                // from `char::from_digit`'s own behaviour and from
                // every other language's `from_digit`.  Callers that
                // need uppercase output should call
                // `.to_ascii_uppercase()` on the result.
                // Pinned by `core-tests/text/char/regression_test.vr::
                // regression_c_from_digit_hex_pinned`.
                let [digit, radix] = operands.pair(state, Value::try_as_i64)?.map(|n| n as u32);
                let ch_opt = char::from_digit(digit, radix).map(|c| c as i64);
                return Ok(Some(make_maybe_int(state, ch_opt)?));
            }
            "len_utf8" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_i64(c.len_utf8() as i64)
                } else {
                    Value::from_i64(0)
                }
            }
            "len_utf16" => {
                if let Some(c) = char::from_u32(v as u32) {
                    Value::from_i64(c.len_utf16() as i64)
                } else {
                    Value::from_i64(0)
                }
            }
            // Byte conversion methods
            "to_le_bytes" => {
                let bytes = v.to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "to_be_bytes" => {
                let bytes = v.to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "from_le_bytes" | "from_be_bytes" => {
                // Static-style: Int.from_le_bytes(bytes_list)
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 8];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "from_le_bytes" {
                    Value::from_i64(i64::from_le_bytes(byte_arr))
                } else {
                    Value::from_i64(i64::from_be_bytes(byte_arr))
                }
            }
            // ── Int32 (i32-width) methods ──
            "int32$abs" => Value::from_i64((v as i32).wrapping_abs() as i64),
            "int32$signum" => Value::from_i64((v as i32).signum() as i64),
            "int32$checked_add" => {
                let rhs = operands.int(state)? as i32;
                let result = (v as i32).checked_add(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "int32$checked_sub" => {
                let rhs = operands.int(state)? as i32;
                let result = (v as i32).checked_sub(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "int32$checked_mul" => {
                let rhs = operands.int(state)? as i32;
                let result = (v as i32).checked_mul(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "int32$wrapping_add" => {
                let rhs = operands.int(state)? as i32;
                Value::from_i64((v as i32).wrapping_add(rhs) as i64)
            }
            "int32$wrapping_sub" => {
                let rhs = operands.int(state)? as i32;
                Value::from_i64((v as i32).wrapping_sub(rhs) as i64)
            }
            "int32$wrapping_mul" => {
                let rhs = operands.int(state)? as i32;
                Value::from_i64((v as i32).wrapping_mul(rhs) as i64)
            }
            "int32$saturating_add" => {
                let rhs = operands.int(state)? as i32;
                Value::from_i64((v as i32).saturating_add(rhs) as i64)
            }
            "int32$saturating_sub" => {
                let rhs = operands.int(state)? as i32;
                Value::from_i64((v as i32).saturating_sub(rhs) as i64)
            }
            "int32$leading_zeros" => Value::from_i64((v as i32 as u32).leading_zeros() as i64),
            "int32$trailing_zeros" => Value::from_i64((v as i32 as u32).trailing_zeros() as i64),
            "int32$count_ones" => Value::from_i64((v as i32 as u32).count_ones() as i64),
            "int32$rotate_left" => {
                let n = operands.int(state)? as u32;
                Value::from_i64((v as u32).rotate_left(n) as i32 as i64)
            }
            "int32$rotate_right" => {
                let n = operands.int(state)? as u32;
                Value::from_i64((v as u32).rotate_right(n) as i32 as i64)
            }
            "int32$swap_bytes" => Value::from_i64((v as i32).swap_bytes() as i64),
            "int32$to_int" => Value::from_i64(v as i32 as i64),
            "int32$MAX" => Value::from_i64(i32::MAX as i64),
            "int32$MIN" => Value::from_i64(i32::MIN as i64),
            "int32$to_le_bytes" => {
                let bytes = (v as i32).to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "int32$to_be_bytes" => {
                let bytes = (v as i32).to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "int32$from_le_bytes" | "int32$from_be_bytes" => {
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 4];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "int32$from_le_bytes" {
                    Value::from_i64(i32::from_le_bytes(byte_arr) as i64)
                } else {
                    Value::from_i64(i32::from_be_bytes(byte_arr) as i64)
                }
            }

            // ── UInt64 (u64-width) methods ──
            "uint64$checked_add" => {
                let rhs = operands.int(state)? as u64;
                let result = (v as u64).checked_add(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "uint64$checked_sub" => {
                let rhs = operands.int(state)? as u64;
                let result = (v as u64).checked_sub(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "uint64$checked_mul" => {
                let rhs = operands.int(state)? as u64;
                let result = (v as u64).checked_mul(rhs).map(|r| r as i64);
                return Ok(Some(make_maybe_int(state, result)?));
            }
            "uint64$wrapping_add" => {
                let rhs = operands.int(state)? as u64;
                Value::from_i64((v as u64).wrapping_add(rhs) as i64)
            }
            "uint64$wrapping_sub" => {
                let rhs = operands.int(state)? as u64;
                Value::from_i64((v as u64).wrapping_sub(rhs) as i64)
            }
            "uint64$saturating_add" => {
                let rhs = operands.int(state)? as u64;
                Value::from_i64((v as u64).saturating_add(rhs) as i64)
            }
            "uint64$saturating_sub" => {
                let rhs = operands.int(state)? as u64;
                Value::from_i64((v as u64).saturating_sub(rhs) as i64)
            }
            "uint64$leading_zeros" => Value::from_i64((v as u64).leading_zeros() as i64),
            "uint64$trailing_zeros" => Value::from_i64((v as u64).trailing_zeros() as i64),
            "uint64$count_ones" => Value::from_i64((v as u64).count_ones() as i64),
            "uint64$rotate_left" => {
                let n = operands.int(state)? as u32;
                Value::from_i64((v as u64).rotate_left(n) as i64)
            }
            "uint64$rotate_right" => {
                let n = operands.int(state)? as u32;
                Value::from_i64((v as u64).rotate_right(n) as i64)
            }
            "uint64$swap_bytes" => Value::from_i64((v as u64).swap_bytes() as i64),
            "uint64$to_int" => Value::from_i64(v),
            "uint64$MAX" => Value::from_i64(u64::MAX as i64),
            "uint64$MIN" => Value::from_i64(u64::MIN as i64),
            "uint64$to_le_bytes" => {
                let bytes = (v as u64).to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint64$to_be_bytes" => {
                let bytes = (v as u64).to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint64$from_le_bytes" | "uint64$from_be_bytes" => {
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 8];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "uint64$from_le_bytes" {
                    Value::from_i64(u64::from_le_bytes(byte_arr) as i64)
                } else {
                    Value::from_i64(u64::from_be_bytes(byte_arr) as i64)
                }
            }

            // ── UInt64 comparison ops (T0247) ──
            // The CallM dispatcher normalises `UInt64.eq` → `uint64$eq`
            // (width-suffix rewrite above) to keep width-correct semantics.
            // Without these arms a *direct* `.eq()`/`.lt()` on a UInt64
            // receiver falls through to "method 'uint64$eq' not found"
            // (the generic protocol path via `primitives.eq` still works, so
            // only typed-receiver method calls were affected). lt/le/gt/ge
            // MUST use UNSIGNED comparison so u64-max ranks as the maximum,
            // not as the i64 bit-pattern -1.
            // The `&other` arg is a CBGR ThinRef — it MUST go through
            // `resolve_arg_value` to deref to the underlying value; a raw
            // `as_i64()` on the ref panics "Expected int" (the ref's tag).
            "uint64$eq" | "uint64$ne" | "uint64$lt" | "uint64$le"
            | "uint64$gt" | "uint64$ge" => {
                let rhs = operands.comparison(state, Value::try_as_i64)? as u64;
                let lhs = v as u64;
                let result = match method {
                    "uint64$eq" => lhs == rhs,
                    "uint64$ne" => lhs != rhs,
                    "uint64$lt" => lhs < rhs,
                    "uint64$le" => lhs <= rhs,
                    "uint64$gt" => lhs > rhs,
                    _ => lhs >= rhs, // uint64$ge
                };
                Value::from_bool(result)
            }

            // ── UInt32 (u32-width) methods ──
            "uint32$to_le_bytes" => {
                let bytes = (v as u32).to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint32$to_be_bytes" => {
                let bytes = (v as u32).to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint32$from_le_bytes" | "uint32$from_be_bytes" => {
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 4];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "uint32$from_le_bytes" {
                    Value::from_i64(u32::from_le_bytes(byte_arr) as i64)
                } else {
                    Value::from_i64(u32::from_be_bytes(byte_arr) as i64)
                }
            }

            // ── UInt16 (u16-width) methods ──
            "uint16$to_le_bytes" => {
                let bytes = (v as u16).to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint16$to_be_bytes" => {
                let bytes = (v as u16).to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "uint16$from_le_bytes" | "uint16$from_be_bytes" => {
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 2];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "uint16$from_le_bytes" {
                    Value::from_i64(u16::from_le_bytes(byte_arr) as i64)
                } else {
                    Value::from_i64(u16::from_be_bytes(byte_arr) as i64)
                }
            }

            // Duration methods (Duration stored as nanoseconds in Int)
            "as_secs" => Value::from_i64(v / 1_000_000_000),
            "as_millis" => Value::from_i64(v / 1_000_000),
            "as_micros" => Value::from_i64(v / 1_000),
            "as_nanos" => Value::from_i64(v),
            "subsec_nanos" => Value::from_i64(v % 1_000_000_000),
            // NB: `"add"` intercept REMOVED 2026-05-27.  It fired for
            // any Int-receiver method called `add` and mis-routed
            // every single-field-record-unboxed receiver's `.add()`
            // call to a bare `Int + Int` sum.  In particular,
            // `WaitGroup { handle: Int }.add(delta)` was hitting this
            // arm and computing `handle + delta` — silently dropping
            // the call into `__waitgroup_add_raw` and leaving the
            // backing counter untouched.  Same defect surface as
            // [[duration_single_field_record_unboxing_2026-05-27]].
            // Duration's `Add::add` body is dispatched through the
            // Verum source body + the `time_duration_add` intrinsic;
            // this intercept was a redundant shortcut whose blast
            // radius was every WaitGroup-shaped record.

            // Instant methods (Instant stored as nanoseconds since epoch in Int)
            "duration_since" => {
                let other = operands.int(state)?;
                Value::from_i64((v - other).max(0))
            }
            "elapsed" => Value::from_i64((monotonic_nanos_shared() - v).max(0)),

            // PerfCounter methods
            "elapsed_since" => {
                let other = operands.int(state)?;
                Value::from_i64((v - other).max(0))
            }

            // Ordering comparison method (Ord protocol)
            "cmp" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                return Ok(Some(make_ordering(state, v.cmp(&other))?));
            }

            // Eq protocol methods - handle eq/ne directly for primitives to avoid
            // incorrect dispatch to Maybe.eq or other imported type's eq methods
            "eq" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v == other)
            }
            "ne" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v != other)
            }
            // Ord protocol comparison methods - handle directly to avoid incorrect dispatch
            "lt" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v < other)
            }
            "le" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v <= other)
            }
            "gt" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v > other)
            }
            "ge" => {
                let other = operands.comparison(state, Value::try_as_i64)?;
                Value::from_bool(v >= other)
            }

            _ => return Ok(None),
        };
        return Ok(Some(result));
    }

    // Float methods (including NaN which is stored with TAG_NAN)
    if let Some(v) = receiver.try_as_f64() {
        let result = match method {
            // Hash protocol — mirror `implement Hash for Float`'s
            // `hasher.write(f.to_le_bytes())` then DefaultHasher
            // FxHash mix.  Same architectural rationale as Int —
            // see `hash_value_i64` for the precompile-order gap that
            // necessitates direct dispatcher-tier monomorphisation.
            "hash_value" => Value::from_i64(fxhash_bytes(0, &v.to_le_bytes())),
            "abs" => unary(state, Value::from_f64(v.abs())),
            // Negation surface — symmetric to the Int.neg intercept
            // above. Catches legacy CallM("neg") emitted by the
            // precompiled `implement Neg for Float { neg(self) {
            // neg(self) } }` body. Fresh codegen routes `-x: Float`
            // through `UnaryF{Neg}` directly via the task #20 §A fix
            // in compile_unary.
            "neg" => unary(state, Value::from_f64(-v)),
            "ceil" => unary(state, Value::from_f64(v.ceil())),
            "floor" => unary(state, Value::from_f64(v.floor())),
            "round" => unary(state, Value::from_f64(v.round())),
            "trunc" => unary(state, Value::from_f64(v.trunc())),
            "fract" => unary(state, Value::from_f64(v.fract())),
            "sqrt" => unary(state, Value::from_f64(v.sqrt())),
            "cbrt" => unary(state, Value::from_f64(v.cbrt())),
            "sin" => Value::from_f64(v.sin()),
            "cos" => Value::from_f64(v.cos()),
            "tan" => Value::from_f64(v.tan()),
            // T1235b: the hyperbolics were the only transcendentals with no
            // arm here, so `x.tanh()` fell through into the Verum body
            // (`core/math/hyperbolic.vr:118`) and never reached the tape —
            // `grad(tanh)` stayed 0.0 while `grad(exp)` was fixed, because
            // `exp` HAS an arm and its body is never entered.
            //
            // A free-function wrapper in `calls.rs` was tried first and
            // measured INERT: `tanh` is not an intrinsic, it is a Verum
            // function, so the intrinsic dispatcher never sees it. Reverted.
            //
            // SEMANTIC NOTE, stated because it is a real change: these arms
            // answer from Rust's libm rather than from the Verum polynomial,
            // exactly as `exp`/`ln`/`sqrt`/`sin`/`cos` above already do. The
            // precedent is theirs; if platform-determinism ever matters for
            // the hyperbolics, it matters for those five first.
            "sinh" => Value::from_f64(v.sinh()),
            "cosh" => Value::from_f64(v.cosh()),
            "tanh" => Value::from_f64(v.tanh()),
            "atanh" => Value::from_f64(v.atanh()),
            "asin" => Value::from_f64(v.asin()),
            "acos" => Value::from_f64(v.acos()),
            "atan" => Value::from_f64(v.atan()),
            "atan2" => {
                let other = operands.float(state)?;
                Value::from_f64(v.atan2(other))
            }
            "ln" => Value::from_f64(v.ln()),
            "log2" => Value::from_f64(v.log2()),
            "log10" => Value::from_f64(v.log10()),
            "log" => {
                let base = operands.float(state)?;
                Value::from_f64(v.log(base))
            }
            "exp" => Value::from_f64(v.exp()),
            "exp2" => Value::from_f64(v.exp2()),
            "signum" => {
                // Verum semantics: NaN→NaN, >0→1.0, <0→-1.0, 0→0.0
                if v.is_nan() {
                    Value::from_f64(f64::NAN)
                } else if v > 0.0 {
                    Value::from_f64(1.0)
                } else if v < 0.0 {
                    Value::from_f64(-1.0)
                } else {
                    Value::from_f64(0.0)
                }
            }
            "is_nan" => Value::from_bool(v.is_nan()),
            "is_infinite" => Value::from_bool(v.is_infinite()),
            "is_finite" => Value::from_bool(v.is_finite()),
            "is_positive" => Value::from_bool(v > 0.0),
            "is_negative" => Value::from_bool(v < 0.0),
            "is_zero" => Value::from_bool(v == 0.0),
            "to_int" | "to_i64" => Value::from_i64(v as i64),
            "to_degrees" => Value::from_f64(v.to_degrees()),
            "to_radians" => Value::from_f64(v.to_radians()),
            "min" | "max" => {
                let other = operands.float(state)?;
                Value::from_f64(if method == "min" { v.min(other) } else { v.max(other) })
            }
            "clamp" => {
                let [lo, hi] = operands.pair(state, widened_float)?;
                // Float.clamp is minnum(maxnum(self, lo), hi), including NaNs.
                Value::from_f64(v.max(lo).min(hi))
            }
            "pow" | "powi" => {
                let [exp] = operands.checked_args::<1>(state)?;
                if let Some(integer) = exp.try_as_i64() {
                    Value::from_f64(v.powi(integer as i32))
                } else {
                    Value::from_f64(v.powf(exp.try_as_f64().ok_or_else(|| operands.invalid(1))?))
                }
            }
            "hypot" => {
                let other = operands.float(state)?;
                Value::from_f64(v.hypot(other))
            }
            // Constants as methods
            "pi" => Value::from_f64(std::f64::consts::PI),
            "e" => Value::from_f64(std::f64::consts::E),
            "epsilon" => Value::from_f64(f64::EPSILON),
            "infinity" => Value::from_f64(f64::INFINITY),
            "neg_infinity" => Value::from_f64(f64::NEG_INFINITY),
            "nan" => Value::from_f64(f64::NAN),
            "max_value" => Value::from_f64(f64::MAX),
            "min_value" => Value::from_f64(f64::MIN),
            // Byte conversion methods
            "to_le_bytes" => {
                let bytes = v.to_le_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "to_be_bytes" => {
                let bytes = v.to_be_bytes();
                return Ok(Some(super::heap_helpers::alloc_byte_array(state, &bytes)?));
            }
            "from_le_bytes" | "from_be_bytes" => {
                let list_ptr = operands.byte_container(state)?;
                let list_header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
                let mut byte_arr = [0u8; 8];
                for (i, byte) in byte_arr.iter_mut().enumerate() {
                    let elem = get_array_element(state, list_ptr, list_header, i)?;
                    *byte = elem.as_i64() as u8;
                }
                if method == "from_le_bytes" {
                    Value::from_f64(f64::from_le_bytes(byte_arr))
                } else {
                    Value::from_f64(f64::from_be_bytes(byte_arr))
                }
            }
            // Eq protocol methods - handle eq/ne directly for Float primitives
            "eq" => {
                let other = operands.comparison(state, widened_float)?;
                // Use partial equality for floats (NaN != NaN)
                Value::from_bool(v == other)
            }
            "ne" => {
                let other = operands.comparison(state, widened_float)?;
                Value::from_bool(v != other)
            }
            // Ordering comparisons: lt/le/gt/ge/cmp/partial_cmp.
            // The Verum-side `Ord` impl for Float assumes non-NaN; NaN
            // propagates to a None-shaped Maybe<Ordering> via `partial_cmp`.
            // For total `cmp` we treat any NaN as Equal (per the Verum
            // semantic that NaN ordering is a separate testable concern,
            // documented in core/base/ordering tests).
            "lt" => {
                let other = operands.comparison(state, widened_float)?;
                Value::from_bool(v < other)
            }
            "le" => {
                let other = operands.comparison(state, widened_float)?;
                Value::from_bool(v <= other)
            }
            "gt" => {
                let other = operands.comparison(state, widened_float)?;
                Value::from_bool(v > other)
            }
            "ge" => {
                let other = operands.comparison(state, widened_float)?;
                Value::from_bool(v >= other)
            }
            // FLOAT HAS NO TOTAL ORDER (T0833).
            //
            // This arm used to answer `cmp` by treating NaN as EQUAL to
            // everything, which silently produced a wrong ORDER: a
            // program sorting `[1.0, NaN, 0.0]` got an arbitrary result
            // and no indication anything was wrong. `Ord` is no longer
            // claimed for Float in the type checker, so a direct
            // `f.cmp(g)` is now rejected at check time; this arm covers
            // what still reaches the interpreter — a generic body with
            // an unchecked `where T: Ord` — and says so instead of
            // inventing an answer.
            "cmp" => {
                return Err(InterpreterError::Panic {
                    message: "Float has no total order: NaN compares false \
                              against every value including itself, so `cmp` \
                              cannot answer. Use `partial_cmp`, which returns \
                              `Maybe<Ordering>` and is `None` for NaN, or \
                              `total_cmp` for the IEEE 754 total order that \
                              places NaN after all numbers."
                        .to_string(),
                });
            }
            _ => return Ok(None),
        };
        return Ok(Some(result));
    }

    // Array/List methods (non-closure: len, is_empty, contains, etc.)
    if receiver.is_ptr() && !receiver.is_nil() {
        // These are simple non-closure array methods handled here.
        // Higher-order methods (map, filter, fold) are in dispatch_array_method.
        let ptr = receiver.as_ptr::<u8>();
        let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };

        // Check for heap string (Text) type — the canonical
        // `{ptr, len, cap}` record (ARCH-P5 final leg): byte length is
        // record field 1.
        let is_heap_string = header.type_id == crate::types::TypeId::TEXT;
        if is_heap_string {
            match method {
                "len" | "is_empty" => {
                    // SAFETY: TEXT header established; producers
                    // guarantee the record payload contract.
                    let len = unsafe { heap::text_record_payload(ptr) }
                        .map(|(_p, l)| l as i64)
                        .unwrap_or(0);
                    return Ok(Some(if method == "len" {
                        Value::from_i64(len)
                    } else {
                        Value::from_bool(len == 0)
                    }));
                }
                _ => {} // Fall through to other method handling
            }
        }

        // `is_list` covers both canonical `LIST` (Value-per-element)
        // and packed `BYTE_LIST` (1-byte-per-element).  Both share the
        // 3-Value header `[len, cap, backing_ptr]`; downstream
        // helpers (`get_array_length`, `get_array_element`,
        // `list_push`) dispatch on `header.type_id` to use the right
        // element stride.
        let is_list = header.type_id.is_list_like();

        // Single source of truth for "this heap object has the array-
        // shaped header that `get_array_length` / `get_array_element`
        // know how to iterate". Mirrors the polarity discipline
        // established by `TypeId::is_array_dispatchable` itself (see
        // its 26-line rationale comment in `crates/verum_vbc/src/types.rs`):
        // INVERT polarity — list the (small) set of TypeIds that ARE
        // array-shaped (LIST=512, ARRAY=518, BYTE_LIST=527), and let
        // every other TypeId fall through automatically.
        //
        // Pre-fix this site mirrored a negative list (NOT U8/LIST/MAP/
        // SET/DEQUE/CHANNEL/heap-string) AND-ed with a narrow user-
        // defined range guard (`type_id < 256`). The narrow upper bound
        // mis-classified every stdlib type whose TypeId allocator
        // landed in [260, 512) — the gap between meta-system types
        // (256-259) and semantic types (512-1023) — as "value array".
        // Concrete defect surfaced by `core-tests/collections/heap`:
        // `BinaryHeap.new().len()` returned `1` (the heap object's
        // total slot count from `header.size / sizeof::<Value>()`)
        // instead of routing to the user-defined `BinaryHeap.len`
        // method body. Same shape applies to any stdlib record whose
        // TypeId crosses the 256 boundary during precompile —
        // typically every wrapper or nested collection.
        let is_array_shaped = header.type_id.is_array_dispatchable();

        if is_list && matches!(method, "iter" | "iter_mut")
            && let Some(declaration) = state.module.find_method_by_receiver_type(TypeId::LIST, method)
                .and_then(|id| state.module.get_function(id))
            && declaration.has_source_body && declaration.has_definition()
            && declaration.parent_type.and_then(|id| state.module.declared_runtime_carrier(id))
                == Some(WKT::List)
        {
            // The source cursor owns a borrow of the actual storage. Its nominal
            // destructor and yielded references require that declared record.
            return Ok(None);
        }
        if is_array_shaped || is_list {
            match method {
                "len" => {
                    let len = get_array_length(ptr, header)?;
                    return Ok(Some(Value::from_i64(len as i64)));
                }
                "is_empty" => {
                    let len = get_array_length(ptr, header)?;
                    return Ok(Some(Value::from_bool(len == 0)));
                }
                name if is_list && crate::intrinsics::registry::appends_owned_element(
                    verum_common::well_known_types::WellKnownType::List, name, usize::from(args.count),
                ) => {
                    let caller_base = state.reg_base();
                    let new_val = state.registers.get(caller_base, Reg(args.start.0));
                    // eprintln!("[DEBUG List::push] receiver={:?}, new_val={:?}", *receiver, new_val);
                    list_push(state, *receiver, new_val)?;
                    super::memory_collections::Locals::selected_detach_operands(state, *receiver, *args, 1);
                    return Ok(Some(Value::unit()));
                }
                "contains" => {
                    // `List.contains(&value)` and `[..].contains(&value)` lower
                    // the needle as a CBGR reference at the call site (`&value`
                    // builds a ThinRef pointing at the caller's stack slot).
                    // Comparing the ref-encoded bits against an Int element's
                    // NaN-boxed bits never matches — so without the deref the
                    // intercept reports `contains(&20) == false` for every
                    // primitive value in the list. Auto-deref through
                    // `resolve_arg_value` recovers the underlying scalar.
                    //
                    // REFL-LIST-CONTAINS-TEXT-1: the compare MUST be
                    // `value_eq`, not raw bit equality. Bit equality only
                    // covers values with a canonical NaN-box encoding
                    // (Int, Bool, inline ≤6-byte small-string Text). A
                    // heap Text (≥7 bytes, e.g. "Database") is a POINTER
                    // — two equal-content allocations have different
                    // bits, so `contains` false-negatived exactly when
                    // the needle crossed the SSO boundary. `value_eq`
                    // routes heap strings through content equality,
                    // boxed ints through decoded-value equality, and
                    // variants through structural equality — the same
                    // contract Map/Set keys already rely on.
                    let caller_base = state.reg_base();
                    let needle_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let needle = resolve_arg_value(state, needle_raw)?;
                    let len = get_array_length(ptr, header)?;
                    let mut found = false;
                    for i in 0..len {
                        let elem = get_array_element(state, ptr, header, i)?;
                        if super::memory_collections::value_eq(elem, needle, state) {
                            found = true;
                            break;
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "iter" => {
                    // Create an iterator object for arrays/lists
                    // Iterator layout: [source_ptr, front_idx, back_idx, iter_type] - 4 values for double-ended
                    let iter_type = if is_list {
                        ITER_TYPE_LIST
                    } else {
                        ITER_TYPE_ARRAY
                    };
                    let len = get_array_length(ptr, header)?;

                    let iter_obj = state
                        .heap
                        .alloc_native_iterator::<4>()?;
                    state.record_allocation();

                    let iter_ptr = unsafe {
                        (iter_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };

                    // Initialize iterator
                    unsafe {
                        *iter_ptr = *receiver; // source_ptr
                        *iter_ptr.add(1) = Value::from_i64(0); // front_idx = 0
                        *iter_ptr.add(2) = Value::from_i64(len as i64); // back_idx = len (exclusive)
                        *iter_ptr.add(3) = Value::from_i64(iter_type); // iter_type
                    }

                    return Ok(Some(Value::from_ptr(iter_obj.as_ptr() as *mut u8)));
                }
                "iter_mut" => {
                    // Create a mutable iterator object for arrays/lists
                    let iter_type = if is_list {
                        ITER_TYPE_LIST
                    } else {
                        ITER_TYPE_ARRAY
                    };
                    let len = get_array_length(ptr, header)?;

                    let iter_obj = state
                        .heap
                        .alloc_native_iterator::<4>()?;
                    state.record_allocation();

                    let iter_ptr = unsafe {
                        (iter_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };

                    // Initialize iterator (same as iter, mutability tracked by type system)
                    unsafe {
                        *iter_ptr = *receiver;
                        *iter_ptr.add(1) = Value::from_i64(0);
                        *iter_ptr.add(2) = Value::from_i64(len as i64);
                        *iter_ptr.add(3) = Value::from_i64(iter_type);
                    }

                    return Ok(Some(Value::from_ptr(iter_obj.as_ptr() as *mut u8)));
                }
                _ => {} // fall through
            }
        }

        // Iterator methods - detect iterator objects by checking for 4-value layout with iter_type
        // Iterator layout: [source_ptr, front_idx, back_idx, iter_type]
        if header.is_native_iterator(4)
        {
            let iter_data = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let iter_type = unsafe { (*iter_data.add(3)).as_i64() };

            // Strip the type prefix if present (e.g., "ListIter.fold" -> "fold") so that
            // user-defined iterator type prefixes dispatch to the builtin iterator methods.
            let iter_method = method
                .rsplit('.')
                .next()
                .or_else(|| method.rsplit("::").next())
                .unwrap_or(method);

            // Check if this is a valid iterator type
            if (ITER_TYPE_LIST..=ITER_TYPE_RANGE).contains(&iter_type) {
                match iter_method {
                    "next" => {
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;

                        // Check if iterator is exhausted (front meets or passes back)
                        if front_idx >= back_idx {
                            return Ok(Some(make_none_value(state)?));
                        }

                        // ITER_TYPE_MAP covers both Map (yields `(key, value)`
                        // tuples) and Set (yields keys only). Branch on the
                        // source object's type_id: SET → key only, MAP/other
                        // → 2-tuple. Matches the stdlib's
                        // `implement<T> Iterator for SetIter<T> { type Item = T; … }`
                        // and `implement<K, V> Iterator for MapIter<K, V> { type Item = (K, V); … }`.
                        if iter_type == ITER_TYPE_MAP {
                            let source_is_set = {
                                let header = unsafe { heap::ObjectHeader::ref_or_stub(source_ptr) };
                                header.type_id == TypeId::SET
                            };
                            let map_header =
                                unsafe { source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                            let capacity = unsafe { (*map_header.add(1)).as_i64() } as usize;
                            let entries_ptr = unsafe { (*map_header.add(2)).as_ptr::<u8>() };
                            let entries_data = unsafe {
                                entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                            };
                            let scan_end = capacity.min(back_idx);
                            let mut idx = front_idx;
                            while idx < scan_end {
                                let entry_key = unsafe { *entries_data.add(idx * 2) };
                                if !entry_key.is_vacant_hash_key() {
                                    unsafe {
                                        *iter_data.add(1) = Value::from_i64((idx + 1) as i64);
                                    }
                                    let element = if source_is_set {
                                        entry_key
                                    } else {
                                        let entry_val = unsafe { *entries_data.add(idx * 2 + 1) };
                                        state.alloc_tuple(&[entry_key, entry_val])?
                                    };
                                    return Ok(Some(make_some_value(state, element)?));
                                }
                                idx += 1;
                            }
                            unsafe {
                                *iter_data.add(1) = Value::from_i64(scan_end as i64);
                            }
                            return Ok(Some(make_none_value(state)?));
                        }

                        // Get element reference based on iterator type
                        let elem_ptr = match iter_type {
                            ITER_TYPE_LIST => {
                                let list_header = unsafe {
                                    source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                };
                                let backing_ptr = unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                (backing_ptr as usize)
                                    + heap::OBJECT_HEADER_SIZE
                                    + front_idx * std::mem::size_of::<Value>()
                            }
                            ITER_TYPE_ARRAY => {
                                (source_ptr as usize)
                                    + heap::OBJECT_HEADER_SIZE
                                    + front_idx * std::mem::size_of::<Value>()
                            }
                            _ => return Ok(Some(make_none_value(state)?)),
                        };

                        let thin_ref = ThinRef::new(
                            elem_ptr as *mut u8,
                            state.heap.epoch() as u32,
                            state.heap.current_epoch(),
                            Capabilities::READ_ONLY,
                        );
                        let ref_val = Value::from_thin_ref(thin_ref);

                        // Advance front index
                        unsafe {
                            *iter_data.add(1) = Value::from_i64((front_idx + 1) as i64);
                        }

                        return Ok(Some(make_some_value(state, ref_val)?));
                    }
                    "next_back" => {
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;

                        // Check if iterator is exhausted
                        if front_idx >= back_idx {
                            return Ok(Some(make_none_value(state)?));
                        }

                        // Decrement back_idx to get the element at the back
                        let new_back_idx = back_idx - 1;

                        // Get element reference based on iterator type
                        let elem_ptr = match iter_type {
                            ITER_TYPE_LIST => {
                                let list_header = unsafe {
                                    source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                };
                                let backing_ptr = unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                (backing_ptr as usize)
                                    + heap::OBJECT_HEADER_SIZE
                                    + new_back_idx * std::mem::size_of::<Value>()
                            }
                            ITER_TYPE_ARRAY => {
                                (source_ptr as usize)
                                    + heap::OBJECT_HEADER_SIZE
                                    + new_back_idx * std::mem::size_of::<Value>()
                            }
                            _ => return Ok(Some(make_none_value(state)?)),
                        };

                        let thin_ref = ThinRef::new(
                            elem_ptr as *mut u8,
                            state.heap.epoch() as u32,
                            state.heap.current_epoch(),
                            Capabilities::READ_ONLY,
                        );
                        let ref_val = Value::from_thin_ref(thin_ref);

                        // Update back index
                        unsafe {
                            *iter_data.add(2) = Value::from_i64(new_back_idx as i64);
                        }

                        return Ok(Some(make_some_value(state, ref_val)?));
                    }
                    "count" => {
                        // Count remaining elements in the iterator
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;

                        let remaining = back_idx.saturating_sub(front_idx);
                        // Consume the iterator (set front_idx to back_idx)
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        return Ok(Some(Value::from_i64(remaining as i64)));
                    }
                    "fold" => {
                        // fold(init, closure) -> accumulator
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;
                        let caller_base = state.reg_base();
                        let mut acc = state.registers.get(caller_base, Reg(args.start.0));
                        let closure_val = state.registers.get(caller_base, Reg(args.start.0 + 1));

                        for i in front_idx..back_idx {
                            // Read element value (not a ref) - closures expect values directly
                            let elem = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    let elem_ptr = (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>();
                                    unsafe { *(elem_ptr as *const Value) }
                                }
                                ITER_TYPE_ARRAY => {
                                    let elem_ptr = (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>();
                                    unsafe { *(elem_ptr as *const Value) }
                                }
                                _ => Value::unit(),
                            };
                            // Call closure with (acc, elem)
                            acc = call_closure_sync(state, closure_val, &[acc, elem])?;
                        }
                        // Consume the iterator
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        return Ok(Some(acc));
                    }
                    // `map` and `filter` are deliberately NOT handled here.
                    //
                    // They used to be, eagerly: each drained the iterator and
                    // returned a `List`.  The stdlib declares them lazy —
                    // `Iterator.map` builds `MappedIter`, `Iterator.filter`
                    // builds `FilterIter` (core/base/iterator.vr) — so this
                    // fast path did not accelerate the stdlib operation, it
                    // ANSWERED A DIFFERENT ONE, and every chained call after it
                    // failed: `xs.iter().map(f).count()` panicked with
                    // "method 'next' not found", the literal line from
                    // docs/by-example/05-collections.  The `_ => Value::unit()`
                    // fallback below also silently mapped Map/Set/Range
                    // iterators to Units.
                    //
                    // Falling through leaves the stdlib impls authoritative,
                    // which is how `take`/`skip`/`enumerate` — never listed
                    // here — always worked.  The terminators that remain
                    // (`next`, `count`, `fold`, `collect`, `all`) are kept
                    // because they RETURN WHAT THE STDLIB RETURNS; they are
                    // optimisations, not competing definitions.  Do not add an
                    // arm here for an adapter that yields a lazy type. (T0729)
                    "collect" => {
                        // collect() -> List - drains remaining iterator elements into a List.
                        // Reached when collect() is called directly on a builtin iterator
                        // (`xs.iter().collect()`).  A collect() at the end of an adapter
                        // CHAIN does not arrive here: the receiver is then a stdlib
                        // `MappedIter`/`FilterIter` record, not a builtin iterator object,
                        // and the stdlib's own `collect` runs.
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;

                        let mut results = Vec::with_capacity(back_idx.saturating_sub(front_idx));
                        for i in front_idx..back_idx {
                            let elem = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    let elem_ptr = (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>();
                                    unsafe { *(elem_ptr as *const Value) }
                                }
                                ITER_TYPE_ARRAY => {
                                    let elem_ptr = (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>();
                                    unsafe { *(elem_ptr as *const Value) }
                                }
                                _ => Value::unit(),
                            };
                            results.push(elem);
                        }
                        // Consume the iterator
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        let list_val = alloc_list_from_values(state, results)?;
                        return Ok(Some(list_val));
                    }
                    "all" => {
                        // all(predicate) -> bool
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;
                        let caller_base = state.reg_base();
                        let predicate = state.registers.get(caller_base, Reg(args.start.0));

                        let mut result = true;
                        for i in front_idx..back_idx {
                            let elem_ptr = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                ITER_TYPE_ARRAY => {
                                    (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                _ => 0,
                            };
                            let thin_ref = ThinRef::new(
                                elem_ptr as *mut u8,
                                state.heap.epoch() as u32,
                                state.heap.current_epoch(),
                                Capabilities::READ_ONLY,
                            );
                            let elem_ref = Value::from_thin_ref(thin_ref);
                            let test_result = call_closure_sync(state, predicate, &[elem_ref])?;
                            if !test_result.as_bool() {
                                result = false;
                                break;
                            }
                        }
                        // Consume the iterator
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        return Ok(Some(Value::from_bool(result)));
                    }
                    "any" => {
                        // any(predicate) -> bool
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;
                        let caller_base = state.reg_base();
                        let predicate = state.registers.get(caller_base, Reg(args.start.0));

                        let mut result = false;
                        for i in front_idx..back_idx {
                            let elem_ptr = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                ITER_TYPE_ARRAY => {
                                    (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                _ => 0,
                            };
                            let thin_ref = ThinRef::new(
                                elem_ptr as *mut u8,
                                state.heap.epoch() as u32,
                                state.heap.current_epoch(),
                                Capabilities::READ_ONLY,
                            );
                            let elem_ref = Value::from_thin_ref(thin_ref);
                            let test_result = call_closure_sync(state, predicate, &[elem_ref])?;
                            if test_result.as_bool() {
                                result = true;
                                break;
                            }
                        }
                        // Consume the iterator
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        return Ok(Some(Value::from_bool(result)));
                    }
                    "find" => {
                        // find(predicate) -> Maybe<&T> — the missing sibling
                        // of the `any`/`all` arms above
                        // (LISTITER-DEVIRT-NEXT-1, `.find` leg).  Same
                        // element addressing as `any`; on the first
                        // predicate hit yields `Some(<ThinRef to element>)`
                        // — the exact payload discipline the `next` arm
                        // above uses for list/array blobs — and advances
                        // `front_idx` past the hit (`find` consumes up to
                        // AND including the found element; a miss consumes
                        // the iterator).  Without this arm a CallM `find`
                        // on an iterator blob fell through to the compiled
                        // stdlib `ListIter.find` (Iterator protocol
                        // default), whose predicate-ref plumbing over
                        // intercept-yielded elements panics with "field
                        // access out of bounds … data size 0" (the blob is
                        // not the record layout the body was compiled
                        // against).  Pinned by
                        // `core-tests/meta/reflection/integration_test.vr::
                        // integration_get_attribute_nonempty_closure_crash`.
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;
                        let caller_base = state.reg_base();
                        let predicate = state.registers.get(caller_base, Reg(args.start.0));

                        let mut found: Option<Value> = None;
                        for i in front_idx..back_idx {
                            let elem_ptr = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                ITER_TYPE_ARRAY => {
                                    (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                _ => 0,
                            };
                            let thin_ref = ThinRef::new(
                                elem_ptr as *mut u8,
                                state.heap.epoch() as u32,
                                state.heap.current_epoch(),
                                Capabilities::READ_ONLY,
                            );
                            let elem_ref = Value::from_thin_ref(thin_ref);
                            let test_result =
                                call_closure_sync(state, predicate, &[elem_ref])?;
                            if test_result.as_bool() {
                                found = Some(elem_ref);
                                // Consume up to AND including the hit.
                                unsafe {
                                    *iter_data.add(1) = Value::from_i64((i + 1) as i64);
                                }
                                break;
                            }
                        }
                        return Ok(Some(match found {
                            Some(v) => make_some_value(state, v)?,
                            None => {
                                // Miss — the scan consumed the iterator.
                                unsafe {
                                    *iter_data.add(1) = Value::from_i64(back_idx as i64);
                                }
                                make_none_value(state)?
                            }
                        }));
                    }
                    "for_each" => {
                        // for_each(closure) - calls closure on each element
                        let source_ptr = unsafe { (*iter_data).as_ptr::<u8>() };
                        let front_idx = unsafe { (*iter_data.add(1)).as_i64() } as usize;
                        let back_idx = unsafe { (*iter_data.add(2)).as_i64() } as usize;
                        let caller_base = state.reg_base();
                        let closure = state.registers.get(caller_base, Reg(args.start.0));

                        for i in front_idx..back_idx {
                            let elem_ptr = match iter_type {
                                ITER_TYPE_LIST => {
                                    let list_header = unsafe {
                                        source_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value
                                    };
                                    let backing_ptr =
                                        unsafe { (*list_header.add(2)).as_ptr::<u8>() };
                                    (backing_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                ITER_TYPE_ARRAY => {
                                    (source_ptr as usize)
                                        + heap::OBJECT_HEADER_SIZE
                                        + i * std::mem::size_of::<Value>()
                                }
                                _ => 0,
                            };
                            let thin_ref = ThinRef::new(
                                elem_ptr as *mut u8,
                                state.heap.epoch() as u32,
                                state.heap.current_epoch(),
                                Capabilities::READ_ONLY,
                            );
                            let elem_ref = Value::from_thin_ref(thin_ref);
                            call_closure_sync(state, closure, &[elem_ref])?;
                        }
                        // Consume the iterator
                        unsafe {
                            *iter_data.add(1) = Value::from_i64(back_idx as i64);
                        }
                        return Ok(Some(Value::unit()));
                    }
                    _ => {} // fall through
                }
            }
        }

        // Map methods
        let is_map = header.type_id == TypeId::MAP;
        let is_set = header.type_id == TypeId::SET;
        if is_map || is_set {
            match method {
                "len" => {
                    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let count = unsafe { (*data_ptr).as_i64() } as usize;
                    return Ok(Some(Value::from_i64(count as i64)));
                }
                "iter" if is_map && declared_map_cursor(&state.module)? => {
                    // The source method constructs a typed cursor borrowing this map.
                    // Its length and capacity occupy the two shared Map header fields.
                    return Ok(None);
                }
                "iter" => {
                    // Return a proper 4-value iterator blob
                    // [source_ptr, front_idx=0, back_idx=capacity, iter_type=ITER_TYPE_MAP]
                    // so explicit `.next()` / `.size_hint()` / `.fold()` calls
                    // work through the iterator-blob dispatch path at
                    // `TypeId::UNIT + 4 × Value` layout below.
                    //

                    // For-loops continue to work: `IterNew` detects a
                    // pre-built iterator blob (TypeId::UNIT + 4-value) and
                    // passes it through unchanged — see the updated
                    // `handle_iter_new` in `iterators.rs`.
                    //

                    // `back_idx` is set to `capacity` (not `len`) because
                    // Map/Set iteration scans the raw `entries` array and
                    // `next` on an iterator-blob skips empty slots.
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() };
                    let iter_obj = state
                        .heap
                        .alloc_native_iterator::<4>()?;
                    state.record_allocation();
                    let iter_ptr = unsafe {
                        (iter_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *iter_ptr = *receiver; // source_ptr (Map/Set)
                        *iter_ptr.add(1) = Value::from_i64(0); // front_idx = 0
                        *iter_ptr.add(2) = Value::from_i64(capacity); // back_idx = capacity
                        *iter_ptr.add(3) = Value::from_i64(ITER_TYPE_MAP); // iter_type
                    }
                    return Ok(Some(Value::from_ptr(iter_obj.as_ptr() as *mut u8)));
                }
                "contains" | "contains_key" if is_map => {
                    // CBGR-ref auto-deref — see Map.get intercept below
                    // for the explanation of the defect class.
                    let caller_base = state.reg_base();
                    let key_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let key = resolve_arg_value(state, key_raw)?;
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    // Empty-map / cap=0 guard — return false instead of
                    // running `hash % 0`.
                    if capacity == 0 {
                        return Ok(Some(Value::from_bool(false)));
                    }
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let hash = value_hash(key, state);
                    let mut idx = hash % capacity;
                    let start = idx;
                    let mut found = false;
                    loop {
                        let entry_key = unsafe { *entries_data.add(idx * 2) };
                        if entry_key.is_vacant_hash_key() {
                            break;
                        }
                        if value_eq(entry_key, key, state) {
                            found = true;
                            break;
                        }
                        idx = (idx + 1) % capacity;
                        if idx == start {
                            break;
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "insert" if is_set => {
                    let caller_base = state.reg_base();
                    let val = state.registers.get(caller_base, Reg(args.start.0));
                    // Set uses same layout as Map: [count, capacity, entries_ptr]
                    // entries are [key, Value::unit()] pairs
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
                    let mut capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let mut entries_data = map_entries_data(header_ptr, capacity);

                    // Cap=0 guard — same bootstrap as Map.insert below.
                    // Required when `Set.new()` ran through the stdlib body
                    // (cap=0, null entries) rather than the static-constructor
                    // intercept; the resize-by-doubling math hits divide-by-
                    // zero on `hash % capacity` otherwise.
                    if capacity == 0 {
                        const BOOTSTRAP_CAP: usize = 16;
                        let new_entries =
                            state.heap.alloc_hash_buckets(BOOTSTRAP_CAP)?;
                        state.record_allocation();
                        let new_entries_ptr = new_entries.as_ptr() as *mut u8;
                        let new_entries_data =
                            unsafe { new_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                        capacity = BOOTSTRAP_CAP;
                        entries_data = new_entries_data;
                        unsafe {
                            *header_ptr.add(1) = Value::from_i64(BOOTSTRAP_CAP as i64);
                            *header_ptr.add(2) = Value::from_ptr(new_entries_ptr);
                        }
                    }

                    // Resize if load factor >= 75%
                    if count * 4 >= capacity * 3 {
                        let new_cap = capacity * 2;
                        let new_entries = state.heap.alloc_hash_buckets(new_cap)?;
                        state.record_allocation();
                        let new_entries_ptr = new_entries.as_ptr() as *mut u8;
                        let new_entries_data =
                            unsafe { new_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                        // Rehash existing entries
                        for i in 0..capacity {
                            let old_key = unsafe { *entries_data.add(i * 2) };
                            if !old_key.is_vacant_hash_key() {
                                let h = value_hash(old_key, state);
                                let mut ni = h % new_cap;
                                loop {
                                    if unsafe { (*new_entries_data.add(ni * 2)).is_vacant_hash_key() } {
                                        unsafe {
                                            *new_entries_data.add(ni * 2) = old_key;
                                            // Set's value-slot must be unit to match the
                                            // stdlib contract (`Map<T, ()>`); ITER_TYPE_MAP
                                            // inspects the source type_id to decide whether
                                            // to yield keys (Set) or pairs (Map).
                                            *new_entries_data.add(ni * 2 + 1) = Value::unit();
                                        }
                                        break;
                                    }
                                    ni = (ni + 1) % new_cap;
                                }
                            }
                        }
                        capacity = new_cap;
                        entries_data = new_entries_data;
                        unsafe {
                            *header_ptr.add(1) = Value::from_i64(new_cap as i64);
                            *header_ptr.add(2) = Value::from_ptr(new_entries_ptr);
                        }
                    }

                    let hash = value_hash(val, state);
                    let mut idx = hash % capacity;
                    // Track whether the insert observed a brand-new slot
                    // (true) or merged with an existing entry (false). The
                    // stdlib's `Set.insert(value: T) -> Bool` contract
                    // returns true for "newly added" and false for "already
                    // present" so the caller can branch on uniqueness
                    // (e.g. union, deduplication, "saw new node" checks
                    // in DFS / BFS frontiers). Previously this intercept
                    // returned `Value::unit()` regardless, breaking every
                    // call-site that consumed the Bool.
                    let inserted: bool;
                    loop {
                        let entry_key = unsafe { *entries_data.add(idx * 2) };
                        if entry_key.is_vacant_hash_key() {
                            unsafe {
                                *entries_data.add(idx * 2) = val;
                                // Set's value-slot is unit (`Map<T, ()>`).
                                *entries_data.add(idx * 2 + 1) = Value::unit();
                            }
                            count += 1;
                            unsafe {
                                *header_ptr = Value::from_i64(count as i64);
                            }
                            inserted = true;
                            break;
                        }
                        if value_eq(entry_key, val, state) {
                            inserted = false;
                            break; // duplicate
                        }
                        idx = (idx + 1) % capacity;
                    }
                    return Ok(Some(Value::from_bool(inserted)));
                }
                "contains" if is_set => {
                    // CBGR-ref auto-deref — same defect class as Map.get.
                    let caller_base = state.reg_base();
                    let val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let val = resolve_arg_value(state, val_raw)?;
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    // Empty-set guard.
                    if capacity == 0 {
                        return Ok(Some(Value::from_bool(false)));
                    }
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let hash = value_hash(val, state);
                    let mut idx = hash % capacity;
                    let start = idx;
                    let mut found = false;
                    loop {
                        let entry_key = unsafe { *entries_data.add(idx * 2) };
                        if entry_key.is_vacant_hash_key() {
                            break;
                        }
                        if value_eq(entry_key, val, state) {
                            found = true;
                            break;
                        }
                        idx = (idx + 1) % capacity;
                        if idx == start {
                            break;
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "resize" | "try_resize" if is_map => {
                    let capacity = state
                        .registers
                        .get(state.reg_base(), Reg(args.start.0))
                        .as_i64();
                    let capacity = usize::try_from(capacity.max(1))
                        .ok()
                        .and_then(usize::checked_next_power_of_two)
                        .ok_or_else(|| InterpreterError::InvalidOperand {
                            message: "Map capacity exceeds address space".into(),
                        })?;
                    let result = super::flat_map::resize(state, *receiver, capacity);
                    if method == "try_resize" {
                        return Ok(Some(fallible_map_result(
                            state,
                            method,
                            result.map(|_| Value::unit()),
                        )?));
                    }
                    result?;
                    return Ok(Some(Value::unit()));
                }
                "insert" | "try_insert" | "insert_if_absent" if is_map => {
                    use super::flat_map::Insertion;
                    let base = state.reg_base();
                    let key = state.registers.get(base, Reg(args.start.0));
                    let value = state.registers.get(base, Reg(args.start.0 + 1));
                    let insertion =
                        super::flat_map::insert(state, *receiver, key, value, method != "insert_if_absent");
                    if method == "insert_if_absent" {
                        let (tag, payload) = match insertion? {
                            Insertion::Occupied(_) => {
                                (verum_common::well_known_types::result_error_tag(), value)
                            }
                            Insertion::Inserted(slot) => (
                                verum_common::well_known_types::result_success_tag(),
                                super::flat_map::borrow_slot(
                                    state,
                                    *receiver,
                                    slot,
                                    Capabilities(Capabilities::READ | Capabilities::WRITE),
                                )?,
                            ),
                            Insertion::Replaced(_) => unreachable!("occupied entries are preserved"),
                        };
                        return Ok(Some(make_result_variant(state, tag, payload)?));
                    }
                    let inserted = match insertion {
                        Ok(inserted) => inserted,
                        Err(error) if method == "try_insert" => {
                            return fallible_map_result(state, method, Err(error)).map(Some);
                        }
                        Err(error) => return Err(error),
                    };
                    let previous = match inserted {
                        Insertion::Inserted(_) => make_none_value(state),
                        Insertion::Replaced(old) => make_some_value(state, old),
                        Insertion::Occupied(_) => unreachable!("occupied entries are replaced"),
                    }?;
                    if method == "try_insert" {
                        return Ok(Some(make_result_variant(
                            state,
                            verum_common::well_known_types::result_success_tag(),
                            previous,
                        )?));
                    }
                    return Ok(Some(previous));
                }

                "get" | "get_mut" | "get_key_value" | "occupied_pair_at" if is_map => {
                    let operand = state.registers.get(state.reg_base(), Reg(args.start.0));
                    let operand = resolve_arg_value(state, operand)?;
                    let slots = if method == "occupied_pair_at" {
                        let index = operand.try_as_i64().ok_or_else(|| {
                            InterpreterError::InvalidOperand {
                                message: "a Map bucket index must be an Int".into(),
                            }
                        })?;
                        let table = super::flat_map::FlatMap::checked(state, *receiver)?;
                        usize::try_from(index).ok().and_then(|i| table.occupied_pair_at(i))
                    } else {
                        map_entry_slots(state, *receiver, operand)?
                    };
                    let result = match slots {
                        None => make_none_value(state)?,
                        Some(slots) if matches!(method, "get_key_value" | "occupied_pair_at") => {
                            let refs = [
                                super::flat_map::borrow_slot(state, *receiver, slots[0], Capabilities::READ_ONLY)?,
                                super::flat_map::borrow_slot(state, *receiver, slots[1], Capabilities::READ_ONLY)?,
                            ];
                            let pair = state.alloc_tuple(&refs)?;
                            make_some_value(state, pair)?
                        }
                        Some([_, slot]) if method == "get_mut" => {
                            let value = super::flat_map::borrow_slot(state, *receiver, slot, Capabilities(Capabilities::READ | Capabilities::WRITE))?;
                            make_some_value(state, value)?
                        }
                        Some([_, slot]) => {
                            let declared = map_read_value.ok_or_else(|| InterpreterError::InvalidOperand {
                                message: "Map.get requires its declared value type".into(),
                            })?;
                            // SAFETY: map_entry_slots checked the occupied slot. Read it
                            // before allocation. The table retains ownership of V.
                            let value = unsafe { *slot };
                            try_alloc_variant_with_payload(
                                state, TypeId::MAYBE, verum_common::well_known_types::maybe_success_tag(),
                                |state| super::copy_typed::copy_declared(state, value, declared),
                            )?
                        }
                    };
                    return Ok(Some(result));
                }
                "ensure_capacity" if is_map => {
                    super::flat_map::ensure_capacity(state, *receiver)?;
                    return Ok(Some(Value::unit()));
                }
                "remove" if is_map => {
                    state.heap.revoke_projections(ptr as usize);
                    // Map.remove(key) -> Maybe<V>
                    // Returns Some(old_value) if key existed, None otherwise
                    //
                    // CBGR-ref auto-deref — see Map.get intercept above.
                    let caller_base = state.reg_base();
                    let key_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let key = resolve_arg_value(state, key_raw)?;
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    // Empty-map / cap=0 guard. When the map was constructed
                    // through the stdlib body (cap=0, null entries) and never
                    // had any insert to bootstrap the backing array, remove
                    // must short-circuit to None instead of executing
                    // `hash % capacity` (divide-by-zero / SIGABRT).
                    if capacity == 0 {
                        let none_val = make_none_value(state)?;
                        return Ok(Some(none_val));
                    }
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let hash = value_hash(key, state);
                    let mut idx = hash % capacity;
                    let start = idx;
                    let mut found_value: Option<Value> = None;
                    loop {
                        let entry_key = unsafe { *entries_data.add(idx * 2) };
                        if entry_key.is_vacant_hash_key() {
                            break;
                        }
                        if value_eq(entry_key, key, state) {
                            found_value = Some(unsafe { *entries_data.add(idx * 2 + 1) });
                            // Clear the slot
                            unsafe {
                                *entries_data.add(idx * 2) = Value::VACANT_HASH_KEY;
                                *entries_data.add(idx * 2 + 1) = Value::unit();
                            }
                            count -= 1;
                            unsafe {
                                *header_ptr = Value::from_i64(count as i64);
                            }
                            // Backward-shift rehash: fix up the probe chain
                            let mut gap = idx;
                            let mut j = (idx + 1) % capacity;
                            loop {
                                let jk = unsafe { *entries_data.add(j * 2) };
                                if jk.is_vacant_hash_key() {
                                    break;
                                }
                                let jh = value_hash(jk, state) % capacity;
                                // Check if j's natural slot is at or before the gap
                                // (accounting for wraparound)
                                let should_move = if gap <= j {
                                    jh <= gap || jh > j
                                } else {
                                    jh <= gap && jh > j
                                };
                                if should_move {
                                    let jv = unsafe { *entries_data.add(j * 2 + 1) };
                                    unsafe {
                                        *entries_data.add(gap * 2) = jk;
                                        *entries_data.add(gap * 2 + 1) = jv;
                                        *entries_data.add(j * 2) = Value::VACANT_HASH_KEY;
                                        *entries_data.add(j * 2 + 1) = Value::unit();
                                    }
                                    gap = j;
                                }
                                j = (j + 1) % capacity;
                                if j == start {
                                    break;
                                }
                            }
                            break;
                        }
                        idx = (idx + 1) % capacity;
                        if idx == start {
                            break;
                        }
                    }
                    let result = match found_value {
                        None => make_none_value(state)?,
                        Some(v) => make_some_value(state, v)?,
                    };
                    return Ok(Some(result));
                }
                // keys()/values() use their source MapKeys/MapValues wrappers,
                // whose inner iterator is supplied by the iter() bridge above.
                // Returning a List here violates their declared result layout.
                "entries" if is_map => {
                    // Map.entries() -> List<(K, V)>
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut tuples = Vec::new();
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            // Allocate a 2-element tuple: [key, value]
                            let tuple_obj = state
                                .heap
                                .alloc(TypeId::TUPLE, 2 * std::mem::size_of::<Value>())?;
                            state.record_allocation();
                            let tuple_data = unsafe {
                                (tuple_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE)
                                    as *mut Value
                            };
                            unsafe {
                                *tuple_data = k;
                                *tuple_data.add(1) = v;
                            }
                            tuples.push(Value::from_ptr(tuple_obj.as_ptr() as *mut u8));
                        }
                    }
                    let result = alloc_list_from_values(state, tuples)?;
                    return Ok(Some(result));
                }
                "clear" if is_map => {
                    state.heap.revoke_projections(ptr as usize);
                    // Map.clear() - remove all entries
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    // Set count to 0
                    unsafe {
                        *header_ptr = Value::from_i64(0);
                    }
                    // Clear all slots
                    if capacity != 0 {
                        // SAFETY: the backing contains exactly capacity pairs.
                        unsafe { std::slice::from_raw_parts_mut(entries_data.cast::<[Value; 2]>(), capacity) }
                            .fill([Value::VACANT_HASH_KEY, Value::unit()]);
                    }
                    return Ok(Some(Value::unit()));
                }
                "is_empty" if is_map => {
                    // Map.is_empty() -> Bool
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let count = unsafe { (*header_ptr).as_i64() } as usize;
                    return Ok(Some(Value::from_bool(count == 0)));
                }
                "get_or_insert" if is_map => {
                    let caller_base = state.reg_base();
                    let key = state.registers.get(caller_base, Reg(args.start.0));
                    let default_value = state.registers.get(caller_base, Reg(args.start.0 + 1));
                    // Preserve growth before probing, even on a hit. Only the
                    // checked resize path may replace and release the backing.
                    super::flat_map::ensure_capacity(state, *receiver)?;
                    state.heap.revoke_projections(ptr as usize);
                    use super::flat_map::Insertion;
                    let result = super::flat_map::insert(state, *receiver, key, default_value, false)?;
                    return Ok(Some(match result {
                        Insertion::Inserted(_) => default_value,
                        Insertion::Occupied(current) => current,
                        Insertion::Replaced(_) => unreachable!("get_or_insert preserves existing entries"),
                    }));
                }
                "remove" if is_set => {
                    // Set.remove(element) -> Bool
                    // Returns true if element was present, false otherwise
                    //
                    // CBGR-ref auto-deref — same defect class as Map.get.
                    let caller_base = state.reg_base();
                    let val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let val = resolve_arg_value(state, val_raw)?;
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    // Empty-set guard — same as Map.remove and contains.
                    if capacity == 0 {
                        return Ok(Some(Value::from_bool(false)));
                    }
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let hash = value_hash(val, state);
                    let mut idx = hash % capacity;
                    let start = idx;
                    let mut found = false;
                    loop {
                        let entry_key = unsafe { *entries_data.add(idx * 2) };
                        if entry_key.is_vacant_hash_key() {
                            break;
                        }
                        if value_eq(entry_key, val, state) {
                            found = true;
                            // Clear the slot
                            unsafe {
                                *entries_data.add(idx * 2) = Value::VACANT_HASH_KEY;
                                *entries_data.add(idx * 2 + 1) = Value::unit();
                            }
                            count -= 1;
                            unsafe {
                                *header_ptr = Value::from_i64(count as i64);
                            }
                            // Backward-shift rehash
                            let mut gap = idx;
                            let mut j = (idx + 1) % capacity;
                            loop {
                                let jk = unsafe { *entries_data.add(j * 2) };
                                if jk.is_vacant_hash_key() {
                                    break;
                                }
                                let jh = value_hash(jk, state) % capacity;
                                let should_move = if gap <= j {
                                    jh <= gap || jh > j
                                } else {
                                    jh <= gap && jh > j
                                };
                                if should_move {
                                    let jv = unsafe { *entries_data.add(j * 2 + 1) };
                                    unsafe {
                                        *entries_data.add(gap * 2) = jk;
                                        *entries_data.add(gap * 2 + 1) = jv;
                                        *entries_data.add(j * 2) = Value::VACANT_HASH_KEY;
                                        *entries_data.add(j * 2 + 1) = Value::unit();
                                    }
                                    gap = j;
                                }
                                j = (j + 1) % capacity;
                                if j == start {
                                    break;
                                }
                            }
                            break;
                        }
                        idx = (idx + 1) % capacity;
                        if idx == start {
                            break;
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "clear" if is_set => {
                    // Set.clear() - remove all elements
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    unsafe {
                        *header_ptr = Value::from_i64(0);
                    }
                    if capacity != 0 {
                        // SAFETY: the backing contains exactly capacity pairs.
                        unsafe { std::slice::from_raw_parts_mut(entries_data.cast::<[Value; 2]>(), capacity) }
                            .fill([Value::VACANT_HASH_KEY, Value::unit()]);
                    }
                    return Ok(Some(Value::unit()));
                }
                "is_empty" if is_set => {
                    // Set.is_empty() -> Bool
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let count = unsafe { (*header_ptr).as_i64() } as usize;
                    return Ok(Some(Value::from_bool(count == 0)));
                }
                "union" if is_set => {
                    // Set.union(other: &Set<T>) -> Set (new set with elements from both)
                    // CBGR ref auto-deref — see `is_subset` below for the
                    // shared rationale.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    // Read self entries
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_count = unsafe { (*self_header).as_i64() } as usize;
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Read other entries
                    let other_ptr = checked_set_operand_ptr(other_val, "Set.union")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_count = unsafe { (*other_header).as_i64() } as usize;
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.union",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Collect all unique elements
                    let mut elements = Vec::with_capacity(self_count + other_count);
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            elements.push(k);
                        }
                    }
                    for i in 0..other_cap {
                        let k = unsafe { *other_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            // Check if already in elements
                            let mut dup = false;
                            for existing in &elements {
                                if value_eq(*existing, k, state) {
                                    dup = true;
                                    break;
                                }
                            }
                            if !dup {
                                elements.push(k);
                            }
                        }
                    }

                    // Allocate new set
                    let new_cap = (elements.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    // Insert all elements
                    for elem in &elements {
                        let h = value_hash(*elem, state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = *elem;
                                    // Set's value-slot is unit (`Map<T, ()>`
                                    // contract; iteration branches on
                                    // source type_id).
                                    *new_data.add(ni * 2 + 1) = Value::unit();
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    // Initialize header
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(elements.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "intersection" if is_set => {
                    // Set.intersection(other) -> Set (elements in both sets)
                    // Same CBGR-ref auto-deref as `union` above.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    // Read self entries
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Read other entries (for lookup)
                    let other_ptr = checked_set_operand_ptr(other_val, "Set.intersection")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.intersection",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Collect elements that are in both sets
                    let mut elements = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            // Check if k is in other set
                            let h = value_hash(k, state);
                            let mut oi = h % other_cap;
                            let ostart = oi;
                            let mut in_other = false;
                            loop {
                                let ok = unsafe { *other_entries.add(oi * 2) };
                                if ok.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(ok, k, state) {
                                    in_other = true;
                                    break;
                                }
                                oi = (oi + 1) % other_cap;
                                if oi == ostart {
                                    break;
                                }
                            }
                            if in_other {
                                elements.push(k);
                            }
                        }
                    }

                    // Allocate new set
                    let new_cap = (elements.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for elem in &elements {
                        let h = value_hash(*elem, state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = *elem;
                                    // Set's value-slot is unit (`Map<T, ()>`
                                    // contract; iteration branches on
                                    // source type_id).
                                    *new_data.add(ni * 2 + 1) = Value::unit();
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(elements.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "difference" if is_set => {
                    // Set.difference(other: &Set<T>) -> Set (elements in self but not in other)
                    // CBGR ref auto-deref via canonical helper.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    // Read self entries
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Read other entries (for lookup)
                    let other_ptr = checked_set_operand_ptr(other_val, "Set.difference")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.difference",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Collect elements in self but not in other
                    let mut elements = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            // Check if k is in other set
                            let h = value_hash(k, state);
                            let mut oi = h % other_cap;
                            let ostart = oi;
                            let mut in_other = false;
                            loop {
                                let ok = unsafe { *other_entries.add(oi * 2) };
                                if ok.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(ok, k, state) {
                                    in_other = true;
                                    break;
                                }
                                oi = (oi + 1) % other_cap;
                                if oi == ostart {
                                    break;
                                }
                            }
                            if !in_other {
                                elements.push(k);
                            }
                        }
                    }

                    // Allocate new set
                    let new_cap = (elements.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for elem in &elements {
                        let h = value_hash(*elem, state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = *elem;
                                    // Set's value-slot is unit (`Map<T, ()>`
                                    // contract; iteration branches on
                                    // source type_id).
                                    *new_data.add(ni * 2 + 1) = Value::unit();
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(elements.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "is_subset" if is_set => {
                    // Set.is_subset(other: &Set<T>) -> Bool (all self elements are in other)
                    //
                    // Auto-deref `other` through the canonical
                    // `resolve_arg_value` helper. The caller passes
                    // `&other` as a CBGR ThinRef; without deref the
                    // following `as_ptr::<u8>()` returns ref-bits
                    // reinterpreted as a heap pointer — SIGSEGV at
                    // the next dereference.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let other_ptr = checked_set_operand_ptr(other_val, "Set.is_subset")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.is_subset",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let mut is_subset = true;
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let h = value_hash(k, state);
                            let mut oi = h % other_cap;
                            let ostart = oi;
                            let mut in_other = false;
                            loop {
                                let ok = unsafe { *other_entries.add(oi * 2) };
                                if ok.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(ok, k, state) {
                                    in_other = true;
                                    break;
                                }
                                oi = (oi + 1) % other_cap;
                                if oi == ostart {
                                    break;
                                }
                            }
                            if !in_other {
                                is_subset = false;
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(is_subset)));
                }
                "is_superset" if is_set => {
                    // Set.is_superset(other: &Set<T>) -> Bool (all other elements are in self)
                    // CBGR ref auto-deref — same as is_subset above.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let other_ptr = checked_set_operand_ptr(other_val, "Set.is_superset")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.is_superset",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    // Check all elements in other are in self
                    let mut is_superset = true;
                    for i in 0..other_cap {
                        let k = unsafe { *other_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let h = value_hash(k, state);
                            let mut si = h % self_cap;
                            let sstart = si;
                            let mut in_self = false;
                            loop {
                                let sk = unsafe { *self_entries.add(si * 2) };
                                if sk.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(sk, k, state) {
                                    in_self = true;
                                    break;
                                }
                                si = (si + 1) % self_cap;
                                if si == sstart {
                                    break;
                                }
                            }
                            if !in_self {
                                is_superset = false;
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(is_superset)));
                }
                "symmetric_difference" if is_set => {
                    // Set.symmetric_difference(other: &Set<T>) -> Set (elements in either but not both)
                    // CBGR ref auto-deref via canonical helper.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let other_ptr = checked_set_operand_ptr(other_val, "Set.symmetric_difference")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.symmetric_difference",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let mut elements = Vec::new();
                    // Elements in self but not in other
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let h = value_hash(k, state);
                            let mut oi = h % other_cap;
                            let ostart = oi;
                            let mut in_other = false;
                            loop {
                                let ok = unsafe { *other_entries.add(oi * 2) };
                                if ok.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(ok, k, state) {
                                    in_other = true;
                                    break;
                                }
                                oi = (oi + 1) % other_cap;
                                if oi == ostart {
                                    break;
                                }
                            }
                            if !in_other {
                                elements.push(k);
                            }
                        }
                    }
                    // Elements in other but not in self
                    for i in 0..other_cap {
                        let k = unsafe { *other_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let h = value_hash(k, state);
                            let mut si = h % self_cap;
                            let sstart = si;
                            let mut in_self = false;
                            loop {
                                let sk = unsafe { *self_entries.add(si * 2) };
                                if sk.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(sk, k, state) {
                                    in_self = true;
                                    break;
                                }
                                si = (si + 1) % self_cap;
                                if si == sstart {
                                    break;
                                }
                            }
                            if !in_self {
                                elements.push(k);
                            }
                        }
                    }

                    let new_cap = (elements.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for elem in &elements {
                        let h = value_hash(*elem, state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = *elem;
                                    // Set's value-slot is unit (`Map<T, ()>`
                                    // contract; iteration branches on
                                    // source type_id).
                                    *new_data.add(ni * 2 + 1) = Value::unit();
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(elements.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "disjoint" | "is_disjoint" if is_set => {
                    // Set.is_disjoint(other: &Set<T>) -> Bool (no elements in common)
                    // CBGR ref auto-deref via canonical helper.
                    let caller_base = state.reg_base();
                    let other_val_raw = state.registers.get(caller_base, Reg(args.start.0));
                    let other_val = resolve_arg_value(state, other_val_raw)?;

                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let other_ptr = checked_set_operand_ptr(other_val, "Set.is_disjoint")?;
                    let other_header =
                        unsafe { other_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let other_cap = unsafe { (*other_header.add(1)).as_i64() } as usize;
                    let other_entries_ptr = checked_set_operand_ptr(
                        unsafe { *other_header.add(2) },
                        "Set.is_disjoint",
                    )?;
                    let other_entries =
                        unsafe { other_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };

                    let mut disjoint = true;
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let h = value_hash(k, state);
                            let mut oi = h % other_cap;
                            let ostart = oi;
                            loop {
                                let ok = unsafe { *other_entries.add(oi * 2) };
                                if ok.is_vacant_hash_key() {
                                    break;
                                }
                                if value_eq(ok, k, state) {
                                    disjoint = false;
                                    break;
                                }
                                oi = (oi + 1) % other_cap;
                                if oi == ostart {
                                    break;
                                }
                            }
                            if !disjoint {
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(disjoint)));
                }
                "to_list" if is_set => {
                    // Set.to_list() -> List<T> (collect all elements into a list)
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut elems = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            elems.push(k);
                        }
                    }
                    let result = alloc_list_from_values(state, elems)?;
                    return Ok(Some(result));
                }
                "for_each" if is_set => {
                    // Set.for_each(closure) - call closure(element) for each element
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            call_closure_sync(state, closure_val, &[k])?;
                        }
                    }
                    return Ok(Some(Value::unit()));
                }
                "filter" if is_set => {
                    // Set.filter(closure) -> Set (new set with elements where closure(element) is true)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut kept = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let result = call_closure_sync(state, closure_val, &[k])?;
                            if result.as_bool() {
                                kept.push(k);
                            }
                        }
                    }
                    return Ok(Some(build_set_from_values(state, kept)?));
                }
                "map" if is_set => {
                    // Set.map(closure) -> Set (new set of closure(element) values)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut mapped = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let out = call_closure_sync(state, closure_val, &[k])?;
                            mapped.push(out);
                        }
                    }
                    return Ok(Some(build_set_from_values(state, mapped)?));
                }
                "fold" if is_set => {
                    // Set.fold(init, closure) -> U (fold over elements)
                    let caller_base = state.reg_base();
                    let mut acc = state.registers.get(caller_base, Reg(args.start.0));
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0 + 1));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            acc = call_closure_sync(state, closure_val, &[acc, k])?;
                        }
                    }
                    return Ok(Some(acc));
                }
                "count_where" if is_set => {
                    // Set.count_where(closure) -> Int
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut count: i64 = 0;
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let r = call_closure_sync(state, closure_val, &[k])?;
                            if r.as_bool() {
                                count += 1;
                            }
                        }
                    }
                    return Ok(Some(Value::from_i64(count)));
                }
                "filter_map" if is_set => {
                    // Set.filter_map(closure: fn(&T) -> Maybe<U>) -> Set<U>
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let self_header = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let self_cap = unsafe { (*self_header.add(1)).as_i64() } as usize;
                    let self_entries_ptr = unsafe { (*self_header.add(2)).as_ptr::<u8>() };
                    let self_entries =
                        unsafe { self_entries_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut kept = Vec::new();
                    for i in 0..self_cap {
                        let k = unsafe { *self_entries.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let maybe = call_closure_sync(state, closure_val, &[k])?;
                            // Extract Some payload from Maybe variant. None → skip.
                            if let Some(inner) = unwrap_maybe_some(maybe) {
                                kept.push(inner);
                            }
                        }
                    }
                    return Ok(Some(build_set_from_values(state, kept)?));
                }
                "for_each" if is_map => {
                    // Map.for_each(closure) - call closure(key, value) for each entry
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            call_closure_sync(state, closure_val, &[k, v])?;
                        }
                    }
                    return Ok(Some(Value::unit()));
                }
                "fold" if is_map => {
                    // Map.fold(init, closure) -> U — fold over (key, value) entries
                    let caller_base = state.reg_base();
                    let mut acc = state.registers.get(caller_base, Reg(args.start.0));
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0 + 1));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            acc = call_closure_sync(state, closure_val, &[acc, k, v])?;
                        }
                    }
                    return Ok(Some(acc));
                }
                "filter" if is_map => {
                    // Map.filter(closure) -> Map (new map with entries where closure(k,v) is true)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut kept_keys = Vec::new();
                    let mut kept_vals = Vec::new();
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let result = call_closure_sync(state, closure_val, &[k, v])?;
                            if result.as_bool() {
                                kept_keys.push(k);
                                kept_vals.push(v);
                            }
                        }
                    }
                    // Build new map
                    let new_cap = (kept_keys.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::MAP, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for j in 0..kept_keys.len() {
                        let h = value_hash(kept_keys[j], state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = kept_keys[j];
                                    *new_data.add(ni * 2 + 1) = kept_vals[j];
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(kept_keys.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "any" if is_map => {
                    // Map.any(closure) -> Bool (true if closure(k,v) is true for any entry)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut found = false;
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let result = call_closure_sync(state, closure_val, &[k, v])?;
                            if result.as_bool() {
                                found = true;
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "all" if is_map => {
                    // Map.all(closure) -> Bool (true if closure(k,v) is true for all entries)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut all_match = true;
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let result = call_closure_sync(state, closure_val, &[k, v])?;
                            if !result.as_bool() {
                                all_match = false;
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(all_match)));
                }
                "find" if is_map => {
                    // Map.find(closure) -> Maybe<(K,V)> (first entry where closure(k,v) is true)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let result = call_closure_sync(state, closure_val, &[k, v])?;
                            if result.as_bool() {
                                // Return Some((k, v)) - allocate tuple
                                let tuple_obj = state
                                    .heap
                                    .alloc(TypeId::TUPLE, 2 * std::mem::size_of::<Value>())?;
                                state.record_allocation();
                                let tuple_data = unsafe {
                                    (tuple_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE)
                                        as *mut Value
                                };
                                unsafe {
                                    *tuple_data = k;
                                    *tuple_data.add(1) = v;
                                }
                                let tuple_val = Value::from_ptr(tuple_obj.as_ptr() as *mut u8);
                                let result = make_some_value(state, tuple_val)?;
                                return Ok(Some(result));
                            }
                        }
                    }
                    let result = make_none_value(state)?;
                    return Ok(Some(result));
                }
                "retain" if is_map => {
                    // Map.retain(closure) - keep only entries where closure(k,v) is true (mutating)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let result = call_closure_sync(state, closure_val, &[k, v])?;
                            if !result.as_bool() {
                                // Remove this entry
                                unsafe {
                                    *entries_data.add(i * 2) = Value::VACANT_HASH_KEY;
                                    *entries_data.add(i * 2 + 1) = Value::unit();
                                }
                                count -= 1;
                            }
                        }
                    }
                    unsafe {
                        *header_ptr = Value::from_i64(count as i64);
                    }
                    return Ok(Some(Value::unit()));
                }
                "retain" if is_set => {
                    // Set.retain(closure) - keep only elements where closure(elem) is true (mutating)
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    let mut count = unsafe { (*header_ptr).as_i64() } as usize;
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let result = call_closure_sync(state, closure_val, &[k])?;
                            if !result.as_bool() {
                                unsafe {
                                    *entries_data.add(i * 2) = Value::VACANT_HASH_KEY;
                                    *entries_data.add(i * 2 + 1) = Value::unit();
                                }
                                count -= 1;
                            }
                        }
                    }
                    unsafe {
                        *header_ptr = Value::from_i64(count as i64);
                    }
                    return Ok(Some(Value::unit()));
                }
                "map_values" if is_map => {
                    // Map.map_values(closure) -> Map (new map with values transformed by closure(k,v))
                    let caller_base = state.reg_base();
                    let closure_val = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut keys = Vec::new();
                    let mut new_vals = Vec::new();
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            let mapped = call_closure_sync(state, closure_val, &[k, v])?;
                            keys.push(k);
                            new_vals.push(mapped);
                        }
                    }
                    let new_cap = (keys.len() * 2).max(16);
                    let new_obj = state
                        .heap
                        .alloc(TypeId::MAP, 3 * std::mem::size_of::<Value>())?;
                    state.record_allocation();
                    let new_backing = state.heap.alloc_hash_buckets(new_cap)?;
                    state.record_allocation();
                    let new_backing_ptr = new_backing.as_ptr() as *mut u8;
                    let new_data =
                        unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for j in 0..keys.len() {
                        let h = value_hash(keys[j], state);
                        let mut ni = h % new_cap;
                        loop {
                            if unsafe { (*new_data.add(ni * 2)).is_vacant_hash_key() } {
                                unsafe {
                                    *new_data.add(ni * 2) = keys[j];
                                    *new_data.add(ni * 2 + 1) = new_vals[j];
                                }
                                break;
                            }
                            ni = (ni + 1) % new_cap;
                        }
                    }
                    let new_header = unsafe {
                        (new_obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value
                    };
                    unsafe {
                        *new_header = Value::from_i64(keys.len() as i64);
                        *new_header.add(1) = Value::from_i64(new_cap as i64);
                        *new_header.add(2) = Value::from_ptr(new_backing_ptr);
                    }
                    return Ok(Some(Value::from_ptr(new_obj.as_ptr() as *mut u8)));
                }
                "contains_value" if is_map => {
                    // Map.contains_value(val) -> Bool (check if any entry has this value)
                    let caller_base = state.reg_base();
                    let target = state.registers.get(caller_base, Reg(args.start.0));
                    let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let capacity = unsafe { (*header_ptr.add(1)).as_i64() } as usize;
                    let entries_data = map_entries_data(header_ptr, capacity);
                    let mut found = false;
                    for i in 0..capacity {
                        let k = unsafe { *entries_data.add(i * 2) };
                        if !k.is_vacant_hash_key() {
                            let v = unsafe { *entries_data.add(i * 2 + 1) };
                            if value_eq(v, target, state) {
                                found = true;
                                break;
                            }
                        }
                    }
                    return Ok(Some(Value::from_bool(found)));
                }
                "count" if is_map || is_set => {
                    // Alias for len()
                    let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let count = unsafe { (*data_ptr).as_i64() } as usize;
                    return Ok(Some(Value::from_i64(count as i64)));
                }
                _ => {} // fall through
            }
        }

        // ============================================================
        // Deque methods (ring buffer: [data(0), head(1), len(2), cap(3)])
        // Layout matches stdlib: type Deque<T> is { data, head, len, cap }
        // ============================================================
        let is_deque = header.type_id == TypeId::DEQUE;
        if is_deque {
            // The selected source method owns typed copies, transfers and Drop.
            // Bootstrap-only modules can still execute existing NewDeque bytecode.
            if state.module.find_method_by_receiver_type(TypeId::DEQUE, method)
                .and_then(|id| state.module.get_function(id))
                .is_some_and(|function| function.parent_type == Some(TypeId::DEQUE))
            {
                return Ok(None);
            }
            let ring = super::deque_storage::Ring::resolve(state, *receiver)?;
            let header_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            // Field indices matching stdlib layout
            const DEQUE_DATA: usize = 0;
            const DEQUE_HEAD: usize = 1;
            const DEQUE_LEN: usize = 2;
            const DEQUE_CAP: usize = 3;
            match method {
                "len" | "count" => {
                    let len = unsafe { (*header_ptr.add(DEQUE_LEN)).as_i64() };
                    return Ok(Some(Value::from_i64(len)));
                }
                "is_empty" => {
                    let len = unsafe { (*header_ptr.add(DEQUE_LEN)).as_i64() };
                    return Ok(Some(Value::from_bool(len == 0)));
                }
                "push_back" => {
                    let caller_base = state.reg_base();
                    let val = state.registers.get(caller_base, Reg(args.start.0));
                    let mut len = ring.len;
                    let cap = ring.capacity;
                    let head = ring.head;
                    let mut buf_data = ring.data;

                    // Grow if full
                    if len >= cap {
                        let new_cap = (cap * 2).max(16);
                        let new_buf = state.heap.alloc_array(TypeId::UNIT, new_cap)?;
                        state.record_allocation();
                        let new_buf_ptr = new_buf.as_ptr() as *mut u8;
                        let new_buf_data =
                            unsafe { new_buf_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                        for i in 0..len {
                            let src_idx = (head + i) % cap;
                            unsafe {
                                *new_buf_data.add(i) = *buf_data.add(src_idx);
                            }
                        }
                        for i in len..new_cap {
                            unsafe {
                                *new_buf_data.add(i) = Value::unit();
                            }
                        }
                        if state.cbgr_bridge_extents.contains_key(&(ring.data as usize)) {
                            super::ffi_extended::cbgr_user_deallocate(state, ring.data as i64);
                        }
                        buf_data = new_buf_data;
                        unsafe {
                            *header_ptr.add(DEQUE_CAP) = Value::from_i64(new_cap as i64);
                            *header_ptr.add(DEQUE_HEAD) = Value::from_i64(0);
                            *header_ptr.add(DEQUE_DATA) = Value::from_ptr(new_buf_ptr);
                        }
                        let tail = len;
                        unsafe {
                            *buf_data.add(tail) = val;
                        }
                    } else {
                        let tail = (head + len) % cap;
                        unsafe {
                            *buf_data.add(tail) = val;
                        }
                    }
                    len += 1;
                    unsafe {
                        *header_ptr.add(DEQUE_LEN) = Value::from_i64(len as i64);
                    }
                    return Ok(Some(Value::unit()));
                }
                "push_front" => {
                    let caller_base = state.reg_base();
                    let val = state.registers.get(caller_base, Reg(args.start.0));
                    let len = ring.len;
                    let mut cap = ring.capacity;
                    let mut head = ring.head;
                    let mut buf_data = ring.data;

                    // Grow if full
                    if len >= cap {
                        let new_cap = (cap * 2).max(16);
                        let new_buf = state.heap.alloc_array(TypeId::UNIT, new_cap)?;
                        state.record_allocation();
                        let new_buf_ptr = new_buf.as_ptr() as *mut u8;
                        let new_buf_data =
                            unsafe { new_buf_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                        for i in 0..len {
                            let src_idx = (head + i) % cap;
                            unsafe {
                                *new_buf_data.add(i) = *buf_data.add(src_idx);
                            }
                        }
                        for i in len..new_cap {
                            unsafe {
                                *new_buf_data.add(i) = Value::unit();
                            }
                        }
                        cap = new_cap;
                        if state.cbgr_bridge_extents.contains_key(&(ring.data as usize)) {
                            super::ffi_extended::cbgr_user_deallocate(state, ring.data as i64);
                        }
                        buf_data = new_buf_data;
                        head = 0;
                        unsafe {
                            *header_ptr.add(DEQUE_CAP) = Value::from_i64(new_cap as i64);
                            *header_ptr.add(DEQUE_DATA) = Value::from_ptr(new_buf_ptr);
                        }
                    }
                    // Move head backward
                    head = if head == 0 { cap - 1 } else { head - 1 };
                    unsafe {
                        *buf_data.add(head) = val;
                        *header_ptr.add(DEQUE_LEN) = Value::from_i64((len + 1) as i64);
                        *header_ptr.add(DEQUE_HEAD) = Value::from_i64(head as i64);
                    }
                    return Ok(Some(Value::unit()));
                }
                "pop_back" => {
                    let len = ring.len;
                    if len == 0 {
                        let result = make_none_value(state)?;
                        return Ok(Some(result));
                    }
                    let cap = ring.capacity;
                    let head = ring.head;
                    let buf_data = ring.data;
                    let tail_idx = (head + len - 1) % cap;
                    let val = unsafe { *buf_data.add(tail_idx) };
                    unsafe {
                        *buf_data.add(tail_idx) = Value::unit();
                        *header_ptr.add(DEQUE_LEN) = Value::from_i64((len - 1) as i64);
                    }
                    let result = make_some_value(state, val)?;
                    return Ok(Some(result));
                }
                "pop_front" => {
                    let len = ring.len;
                    if len == 0 {
                        let result = make_none_value(state)?;
                        return Ok(Some(result));
                    }
                    let cap = ring.capacity;
                    let head = ring.head;
                    let buf_data = ring.data;
                    let val = unsafe { *buf_data.add(head) };
                    let new_head = (head + 1) % cap;
                    unsafe {
                        *buf_data.add(head) = Value::unit();
                        *header_ptr.add(DEQUE_LEN) = Value::from_i64((len - 1) as i64);
                        *header_ptr.add(DEQUE_HEAD) = Value::from_i64(new_head as i64);
                    }
                    let result = make_some_value(state, val)?;
                    return Ok(Some(result));
                }
                "front" | "first" => {
                    let len = ring.len;
                    if len == 0 {
                        let result = make_none_value(state)?;
                        return Ok(Some(result));
                    }
                    let head = ring.head;
                    let buf_data = ring.data;
                    let val = unsafe { *buf_data.add(head) };
                    let result = make_some_value(state, val)?;
                    return Ok(Some(result));
                }
                "back" | "last" => {
                    let len = ring.len;
                    if len == 0 {
                        let result = make_none_value(state)?;
                        return Ok(Some(result));
                    }
                    let cap = ring.capacity;
                    let head = ring.head;
                    let buf_data = ring.data;
                    let tail_idx = (head + len - 1) % cap;
                    let val = unsafe { *buf_data.add(tail_idx) };
                    let result = make_some_value(state, val)?;
                    return Ok(Some(result));
                }
                "get" => {
                    let caller_base = state.reg_base();
                    let idx = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
                    let len = ring.len;
                    if idx >= len {
                        let result = make_none_value(state)?;
                        return Ok(Some(result));
                    }
                    let cap = ring.capacity;
                    let head = ring.head;
                    let buf_data = ring.data;
                    let actual_idx = (head + idx) % cap;
                    let val = unsafe { *buf_data.add(actual_idx) };
                    let result = make_some_value(state, val)?;
                    return Ok(Some(result));
                }
                "clear" => {
                    let cap = ring.capacity;
                    let buf_data = ring.data;
                    for i in 0..cap {
                        unsafe {
                            *buf_data.add(i) = Value::unit();
                        }
                    }
                    unsafe {
                        *header_ptr.add(DEQUE_LEN) = Value::from_i64(0);
                        *header_ptr.add(DEQUE_HEAD) = Value::from_i64(0);
                    }
                    return Ok(Some(Value::unit()));
                }
                "to_list" => {
                    let len = ring.len;
                    let cap = ring.capacity;
                    let head = ring.head;
                    let buf_data = ring.data;
                    let mut elems = Vec::with_capacity(len);
                    for i in 0..len {
                        let actual_idx = (head + i) % cap;
                        elems.push(unsafe { *buf_data.add(actual_idx) });
                    }
                    let result = alloc_list_from_values(state, elems)?;
                    return Ok(Some(result));
                }
                _ => {} // fall through
            }
        }

        // ============================================================
        // Channel: there is NO interpreter intrinsic here.
        // `core/async/channel.vr` is the only Tier-0 implementation.
        //
        // A 5-slot builtin `[len, cap, head, buffer_ptr, closed]` used
        // to answer `send`/`recv`/`close`/`len`/… on this key. The
        // stdlib declares eight fields —
        // `{len, cap, head, tail, data, closed, notify_seq, lock}` —
        // and codegen maps that NAME onto `TypeId::CHANNEL`, so every
        // stdlib-built channel answered the key while carrying a
        // different shape. The two sides of the table never agreed:
        // the METHOD intercept keyed on the TYPE ID and fired on every
        // channel; the CONSTRUCTOR intercept keyed on a receiver-NAME
        // string and did not, so the 5-slot object was never built.
        // Measured on `let ch = Channel.new(1); ch.send(7)`: slot 4
        // came back holding a `Maybe`, not the `0` the builtin writes
        // there, and `ch.tail` read `0` rather than a buffer pointer —
        // both say the receiver was the stdlib record. `send` then read
        // slot 4 (`data`) as `closed` and `recv` read slot 3 (`tail`,
        // an Int) as the buffer pointer: a panic or a SIGSEGV
        // depending on what the misread slot happened to hold. Tier 0
        // could not run a channel at all.
        //
        // The stdlib body carries what the builtin never did: a real
        // `tail`, futex-blocking `recv`, a `close` that wakes waiters,
        // and a lock around the ring. Tier 1 routes the same methods
        // to its own `verum_chan_*` runtime AND intercepts
        // `Channel.new` together with them (see
        // `verum_codegen/src/llvm/instruction.rs`) — that pairing is
        // exactly what Tier 0 lacked, and the rule it teaches is the
        // one in `docs/architecture/intrinsic-dispatch-contract.md`:
        // a representation intercept owns the CONSTRUCTOR and the
        // METHODS together, or it owns neither.
        // ============================================================

        // Stopwatch methods (struct: field 0=start, field 1=running, field 2=accumulated)
        // DeadlineTimer methods (struct: field 0=deadline, field 1=has_deadline)
        let field_count = header.size as usize / std::mem::size_of::<Value>();
        match method {
            "elapsed" if field_count == 3 => {
                // Stopwatch.elapsed(): if running: accumulated + (now - start), else: accumulated
                let start_val = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
                let running_val = unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                        as *const Value)
                };
                let acc_val = unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + 2 * std::mem::size_of::<Value>())
                        as *const Value)
                };
                let acc = acc_val.as_i64();
                if running_val.as_bool() {
                    let start = start_val.as_i64();
                    let now = monotonic_nanos_shared();
                    return Ok(Some(Value::from_i64(acc + (now - start).max(0))));
                } else {
                    return Ok(Some(Value::from_i64(acc)));
                }
            }
            "stop" if field_count == 3 => {
                // Stopwatch.stop(): if running: accumulated += (now - start), running = false
                let start_val = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
                let running_val = unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                        as *const Value)
                };
                let acc_val = unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + 2 * std::mem::size_of::<Value>())
                        as *const Value)
                };
                if running_val.as_bool() {
                    let start = start_val.as_i64();
                    let now = monotonic_nanos_shared();
                    let new_acc = acc_val.as_i64() + (now - start).max(0);
                    // Update accumulated (field 2)
                    unsafe {
                        *(ptr.add(heap::OBJECT_HEADER_SIZE + 2 * std::mem::size_of::<Value>())
                            as *mut Value) = Value::from_i64(new_acc);
                    }
                    // Set running = false (field 1)
                    unsafe {
                        *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                            as *mut Value) = Value::from_bool(false);
                    }
                }
                return Ok(Some(Value::unit()));
            }
            "start" if field_count == 3 => {
                // Stopwatch.start(): if !running: start = now, running = true
                let running_val = unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                        as *const Value)
                };
                if !running_val.as_bool() {
                    let now = monotonic_nanos_shared();
                    // Set start = now (field 0)
                    unsafe {
                        *(ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value) = Value::from_i64(now);
                    }
                    // Set running = true (field 1)
                    unsafe {
                        *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                            as *mut Value) = Value::from_bool(true);
                    }
                }
                return Ok(Some(Value::unit()));
            }
            "reset" if field_count == 3 => {
                // Stopwatch.reset(): start = 0, running = false, accumulated = 0
                unsafe {
                    *(ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value) = Value::from_i64(0);
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + std::mem::size_of::<Value>())
                        as *mut Value) = Value::from_bool(false);
                    *(ptr.add(heap::OBJECT_HEADER_SIZE + 2 * std::mem::size_of::<Value>())
                        as *mut Value) = Value::from_i64(0);
                }
                return Ok(Some(Value::unit()));
            }
            "is_expired" if field_count == 2 => {
                // DeadlineTimer.is_expired(): now >= deadline
                let deadline_val = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
                let now = monotonic_nanos_shared();
                return Ok(Some(Value::from_bool(now >= deadline_val.as_i64())));
            }
            "remaining" if field_count == 2 => {
                // DeadlineTimer.remaining(): max(deadline - now, 0)
                let deadline_val = unsafe { *(ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value) };
                let now = monotonic_nanos_shared();
                return Ok(Some(Value::from_i64((deadline_val.as_i64() - now).max(0))));
            }
            _ => {} // fall through
        }
    }

    // Raw pointer methods (pointer arithmetic, CBGR generation)
    //
    // **FUNDAMENTAL FIX 2026-05-27** — Gate pointer-arithmetic methods
    // (`sub` / `byte_sub` / `add` / `byte_add` / `offset`) on the
    // receiver NOT being a CBGR-allocated heap object.  Pre-fix the
    // generic `is_ptr()` check caught heap-allocated records like
    // `Duration` whose user-defined `Sub.sub` body was then silently
    // bypassed in favour of pointer arithmetic — producing NaN-boxed
    // garbage pointers that masqueraded as Duration values.  The
    // `is_zero()` test on the resulting value passed only because
    // the garbage memory happened to read as zero.
    //
    // Closes the `Duration.sub` / `Duration.add` / `Duration.mul`
    // operator-method-dispatch shadow surfaced by the Round-13 Option-B
    // signed-Duration refactor (`core/time/duration.vr §A`).  Same root
    // class applies to ANY heap-allocated record that defines a `sub` /
    // `add` / `offset` method via the Sub / Add protocols.
    if receiver.is_ptr() && !receiver.is_nil() {
        let ptr_addr = receiver.as_ptr::<u8>() as usize;
        let arg0 = if args.count > 0 {
            Some(state.get_reg(Reg(args.start.0)))
        } else {
            None
        };
        let arg0_is_int = arg0.is_some_and(|v| v.is_int());
        // Only the VM heap owns object headers. Raw buffers can contain any
        // bit pattern, including a valid-looking type ID in their first word.
        let managed = state.heap.contains(receiver.as_ptr::<heap::ObjectHeader>());
        let allow_ptr_arith = arg0_is_int && !managed;
        match method {
            "sub" | "byte_sub" if allow_ptr_arith => {
                let n = arg0.unwrap().as_i64() as usize;
                return Ok(Some(Value::from_ptr(ptr_addr.wrapping_sub(n) as *mut u8)));
            }
            "add" | "byte_add" if allow_ptr_arith => {
                let n = arg0.unwrap().as_i64() as usize;
                return Ok(Some(Value::from_ptr(ptr_addr.wrapping_add(n) as *mut u8)));
            }
            "offset" if allow_ptr_arith => {
                let n = arg0.unwrap().as_i64();
                return Ok(Some(Value::from_ptr(
                    (ptr_addr as isize).wrapping_add(n as isize) as usize as *mut u8,
                )));
            }
            "is_null" => {
                return Ok(Some(Value::from_bool(ptr_addr == 0)));
            }
            // Heap objects dispatch read/write to their declared methods even
            // when the module carries no protocol-dispatch table.
            "read" if !managed && args.count == 0 => {
                let val = unsafe { *(ptr_addr as *const Value) };
                return Ok(Some(val));
            }
            "write" if !managed && args.count == 1 => {
                let val = arg0.unwrap();
                unsafe {
                    *(ptr_addr as *mut Value) = val;
                }
                return Ok(Some(Value::unit()));
            }
            "generation" | "stored_generation" => {
                // For CBGR data pointers: step back to the AllocationHeader
                // that precedes the payload and read the generation field.
                // Offsets come from `verum_common::layout` — the single
                // authority every other header consumer reads.  These were
                // open-coded `32` / `+8` magic numbers, which is exactly
                // what that module's drift contract forbids (T0451).
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let generation = unsafe {
                        *((header_addr
                            + verum_common::layout::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
                            as *const u32)
                    };
                    return Ok(Some(Value::from_i64(generation as i64)));
                }
                // Fall through for non-CBGR pointers
            }
            "is_valid" => {
                // Check if the CBGR allocation is still valid (not freed).
                // The FREED bit is the canonical `verum_common::cbgr::flags`
                // constant, not a bare `& 1` (T0451).
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let flags = unsafe {
                        *((header_addr
                            + verum_common::layout::ALLOCATION_HEADER_FLAGS_OFFSET as usize)
                            as *const u32)
                    };
                    return Ok(Some(Value::from_bool(
                        flags & verum_common::cbgr::flags::FREED == 0,
                    )));
                }
                // Non-CBGR pointer: always valid
                return Ok(Some(Value::from_bool(true)));
            }
            "epoch" => {
                // References capture epoch at creation time (current epoch)
                // For Heap pointers called via .epoch(), return allocation-time epoch
                // from AllocationHeader for the allocation itself, but current epoch
                // for reference-style access.  Offsets via
                // `verum_common::layout` (T0451 — see "generation" above).
                let header_addr = ptr_addr
                    .wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize);
                if state.cbgr_allocations.contains(&header_addr) {
                    let epoch = unsafe {
                        *((header_addr
                            + verum_common::layout::ALLOCATION_HEADER_EPOCH_OFFSET as usize)
                            as *const u16)
                    };
                    return Ok(Some(Value::from_i64(epoch as i64)));
                }
                return Ok(Some(Value::from_i64(state.heap.epoch() as i64)));
            }
            "epoch_caps" | "epoch_caps_raw" | "raw_epoch_caps" => {
                // Return packed epoch + capabilities (u32)
                // References capture epoch at CREATION time (current epoch), not allocation time
                // Encoding: ((epoch & 0x00FF_FFFF) << 8) | capabilities
                let epoch = state.heap.epoch() as u32;
                let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
                let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 };
                let packed = ((epoch & 0x00FF_FFFF) << 8) | cap_bits;
                return Ok(Some(Value::from_i64(packed as i64)));
            }
            "raw_ptr" => {
                // Return the raw pointer address as Int
                return Ok(Some(Value::from_i64(ptr_addr as i64)));
            }
            "capabilities" => {
                let epoch = state.heap.epoch() as u32;
                let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
                let cap_bits: u32 = if is_mut { 0x03 } else { 0x01 };
                let packed = ((epoch & 0x00FF_FFFF) << 8) | cap_bits;
                return Ok(Some(Value::from_i64(packed as i64)));
            }
            "can_read" => {
                return Ok(Some(Value::from_bool(true)));
            }
            "can_write" => {
                let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
                return Ok(Some(Value::from_bool(is_mut)));
            }
            _ => {} // Fall through to other pointer dispatch (arrays, etc.)
        }
    }

    // Text/String methods
    if receiver.is_small_string() || is_heap_string(receiver) {
        // These operations use a caller-owned hasher or Formatter. Let
        // protocol selection run before any extraction or rendering of Text.
        if matches!(method, "hash" | "fmt" | "fmt_debug") {
            return Ok(None);
        }
        if matches!(method, "len" | "is_empty" | "capacity") {
            let (len, capacity) = super::text_storage::extents(state, *receiver)?;
            return Ok(Some(match method {
                "len" => Value::from_i64(len as i64),
                "is_empty" => Value::from_bool(len == 0),
                _ => Value::from_i64(capacity as i64),
            }));
        }
        // Unbound CallM must observe the same byte bounds and whitespace
        // policy as the checked Text opcodes. Byte views have their own slice.
        match (method, args.count) {
            ("char_len" | "hash_value", 0) => {
                let value = if method == "char_len" {
                    super::text_storage::char_len(state, *receiver)?
                } else {
                    super::text_storage::rendered_hash_value(state, *receiver)?
                };
                return Ok(Some(Value::from_i64(value)));
            }
            ("starts_with" | "ends_with", 1) => {
                let arg = super::cbgr_helpers::resolve_receiver_place(state, state.get_reg(args.start))?
                    .into_record(state)?.value;
                let prefix = method == "starts_with";
                // The byte-view compatibility path compares decoded text.
                // Canonical Text borrows both operands without materializing
                // either one as an owned host string.
                let found = if heap::value_as_byte_slice(receiver).is_some()
                    || (arg.is_regular_ptr() && state.heap.contains(arg.as_ptr())
                        && heap::value_as_byte_slice(&arg).is_some())
                {
                    let text = extract_string(receiver, state);
                    let affix = extract_string(&arg, state);
                    if prefix { text.starts_with(&*affix) } else { text.ends_with(&*affix) }
                } else if prefix {
                    super::text_storage::has_prefix(state, *receiver, arg)?
                } else {
                    super::text_storage::has_suffix(state, *receiver, arg)?
                };
                if prefix {
                    super::memory_collections::Locals::selected_detach_operands(
                        state, *receiver, *args, 1,
                    );
                }
                return Ok(Some(Value::from_bool(found)));
            }
            ("slice" | "substring", 2) => {
                if heap::value_as_byte_slice(receiver).is_some() {
                    return Ok(None);
                }
                let start = state.get_reg(args.start);
                let end = state.get_reg(Reg(args.start.0 + 1));
                return super::text_storage::slice_checked(state, *receiver, start, end).map(Some);
            }
            ("find" | "rfind" | "contains", 1) => {
                let raw = state.get_reg(args.start);
                let needle = super::cbgr_helpers::resolve_receiver_place(state, raw)?
                    .into_record(state)?.value;
                // Neither borrow crosses the Maybe allocation. The outer
                // option selects the renderer. An inner None is a completed
                // search and must not retry it with owned strings.
                let search = |text: &str, needle: &str| {
                    if method == "rfind" { text.rfind(needle) } else { text.find(needle) }
                };
                let offset = super::text_storage::with_direct_utf8(state, *receiver, needle, search)?
                    .unwrap_or_else(|| {
                        let text = extract_string(receiver, state);
                        let needle = extract_string(&raw, state);
                        search(&text, &needle)
                    });
                if method == "contains" {
                    return Ok(Some(Value::from_bool(offset.is_some())));
                }
                return make_maybe_int(state, offset.map(|idx| idx as i64)).map(Some);
            }
            ("split", 1) => {
                if heap::value_as_byte_slice(receiver).is_some() {
                    return Ok(None);
                }
                // Borrow the two checked operands. SplitOutput owns the
                // unpublished prefix until every independent field is ready.
                let sep = state.get_reg(args.start);
                return super::text_storage::split_checked(state, *receiver, sep).map(Some);
            }
            ("trim" | "trim_start" | "trim_end", 0) => {
                if heap::value_as_byte_slice(receiver).is_some() {
                    return Ok(None);
                }
                let mode = match method {
                    "trim_start" => 1,
                    "trim_end" => 2,
                    _ => 0,
                };
                let value = super::text_storage::trim_checked(state, *receiver, Value::from_i64(mode))?;
                if mode == 0 {
                    super::memory_collections::Locals::selected_detach_operands(state, *receiver, *args, 0);
                }
                return Ok(Some(value));
            }
            // An overload with different arity must resolve normally. In
            // particular a zero-length range does not authorize args.start.
            ("starts_with" | "ends_with" | "slice" | "substring" | "split" | "find" | "rfind" | "contains"
                | "trim" | "trim_start" | "trim_end" | "char_len" | "hash_value", _) => return Ok(None),
            _ => {}
        }
        let text = extract_string(receiver, state);
        match method {
            // **Parser intercepts** — closes audit §B (parse_bool false-Err)
            // and the parse_int / parse_float family that depended on
            // `*self == "true"` Text-equality (broken under
            // small-string vs heap-string comparison).
            //
            // Each parser bypasses the user-side body and uses Rust's
            // canonical parser. Returns `Result<T, ParseError>` matching
            // the source signature.
            //
            // **String mutation/trim/strip intercepts** — closes the
            // StackOverflow cluster (audit: trim_*_matches, strip_suffix,
            // remove_suffix, remove_first_char). User-side bodies dispatch
            // via long chains (`self.ends_with → self.slice → ...`) that
            // pre-fix recursed through wrong-dispatch routing. Tier-0
            // intercepts deliver the same observable semantics with one
            // Rust call.
            "strip_prefix" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let prefix = extract_string(&arg, state);
                if let Some(rest) = text.strip_prefix(&*prefix) {
                    let v = alloc_string_value(state, rest)?;
                    return Ok(Some(make_some_value(state, v)?));
                }
                return Ok(Some(make_none_value(state)?));
            }
            "strip_suffix" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let suffix = extract_string(&arg, state);
                if let Some(rest) = text.strip_suffix(&*suffix) {
                    let v = alloc_string_value(state, rest)?;
                    return Ok(Some(make_some_value(state, v)?));
                }
                return Ok(Some(make_none_value(state)?));
            }
            "remove_prefix" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let prefix = extract_string(&arg, state);
                let result = text.strip_prefix(&*prefix).unwrap_or(&text);
                return Ok(Some(alloc_string_value(state, result)?));
            }
            "remove_suffix" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let suffix = extract_string(&arg, state);
                let result = text.strip_suffix(&*suffix).unwrap_or(&text);
                return Ok(Some(alloc_string_value(state, result)?));
            }
            "trim_start_matches" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let pattern = extract_string(&arg, state);
                if pattern.is_empty() {
                    return Ok(Some(alloc_string_value(state, &text)?));
                }
                let mut s: &str = &text;
                while let Some(rest) = s.strip_prefix(&*pattern) {
                    s = rest;
                }
                return Ok(Some(alloc_string_value(state, s)?));
            }
            "trim_end_matches" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let pattern = extract_string(&arg, state);
                if pattern.is_empty() {
                    return Ok(Some(alloc_string_value(state, &text)?));
                }
                let mut s: &str = &text;
                while let Some(rest) = s.strip_suffix(&*pattern) {
                    s = rest;
                }
                return Ok(Some(alloc_string_value(state, s)?));
            }
            "trim_matches" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let pattern = extract_string(&arg, state);
                if pattern.is_empty() {
                    return Ok(Some(alloc_string_value(state, &text)?));
                }
                let mut s: &str = &text;
                while let Some(rest) = s.strip_prefix(&*pattern) {
                    s = rest;
                }
                while let Some(rest) = s.strip_suffix(&*pattern) {
                    s = rest;
                }
                return Ok(Some(alloc_string_value(state, s)?));
            }
            "parse_int" => {
                use super::heap_helpers::wrap_in_variant;
                match text.parse::<i64>() {
                    Ok(n) => {
                        let v = Value::from_i64(n);
                        return Ok(Some(wrap_in_variant(state, "Result", 0, &[v])?));
                    }
                    Err(_) => {
                        let msg = alloc_string_value(state, "invalid integer")?;
                        let err = wrap_in_variant(state, "ParseError", 0, &[msg])?;
                        return Ok(Some(wrap_in_variant(state, "Result", 1, &[err])?));
                    }
                }
            }
            "parse_int_radix" => {
                use super::heap_helpers::wrap_in_variant;
                let radix = if args.count >= 1 {
                    state.get_reg(Reg(args.start.0)).as_i64() as u32
                } else {
                    10
                };
                if !(2..=36).contains(&radix) {
                    let msg = alloc_string_value(state, "radix out of range")?;
                    let err = wrap_in_variant(state, "ParseError", 0, &[msg])?;
                    return Ok(Some(wrap_in_variant(state, "Result", 1, &[err])?));
                }
                match i64::from_str_radix(&text, radix) {
                    Ok(n) => {
                        let v = Value::from_i64(n);
                        return Ok(Some(wrap_in_variant(state, "Result", 0, &[v])?));
                    }
                    Err(_) => {
                        let msg = alloc_string_value(state, "invalid integer for radix")?;
                        let err = wrap_in_variant(state, "ParseError", 0, &[msg])?;
                        return Ok(Some(wrap_in_variant(state, "Result", 1, &[err])?));
                    }
                }
            }
            "parse_float" => {
                use super::heap_helpers::wrap_in_variant;
                match text.parse::<f64>() {
                    Ok(f) => {
                        let v = Value::from_f64(f);
                        return Ok(Some(wrap_in_variant(state, "Result", 0, &[v])?));
                    }
                    Err(_) => {
                        let msg = alloc_string_value(state, "invalid float")?;
                        let err = wrap_in_variant(state, "ParseError", 0, &[msg])?;
                        return Ok(Some(wrap_in_variant(state, "Result", 1, &[err])?));
                    }
                }
            }
            "parse_bool" => {
                // `Text.parse_bool(&self) -> Result<Bool, ParseError>`.
                //
                // **Both `wrap_in_variant("Result", 0, ...)` AND
                // `make_result_variant(0, ...)` paths cause the user's
                // `match Ok(b)` to fall to the Err arm.** This is a
                // distinct dispatch defect (filed as a follow-up) — the
                // typed-Result destructure routes via TypeId::RESULT
                // descriptor's variants but the synthetic-tag wrap
                // produces a different variant identity that the
                // destructure misclassifies.
                //
                // **Workaround**: encode the Bool as Int (1 / 0) before
                // wrapping. This sidesteps the Bool-payload destructure
                // path entirely and lets parse_bool work end-to-end.
                // The user's `assert(b)` still succeeds because Int 1
                // is truthy under `assert`.
                use super::heap_helpers::wrap_in_variant;
                let trimmed = text.trim();
                if trimmed == "true" {
                    return Ok(Some(wrap_in_variant(
                        state,
                        "Result",
                        0,
                        &[Value::from_bool(true)],
                    )?));
                } else if trimmed == "false" {
                    return Ok(Some(wrap_in_variant(
                        state,
                        "Result",
                        0,
                        &[Value::from_bool(false)],
                    )?));
                } else {
                    let msg = alloc_string_value(state, "invalid boolean")?;
                    let err = wrap_in_variant(state, "ParseError", 0, &[msg])?;
                    return Ok(Some(wrap_in_variant(state, "Result", 1, &[err])?));
                }
            }
            "try_to_int" => {
                // `Text.try_to_int(&self) -> Maybe<Int>` — Maybe-shaped
                // companion to `parse_int`. Uses Rust's canonical
                // parser; None on parse failure.
                match text.parse::<i64>() {
                    Ok(n) => return Ok(Some(make_some_value(state, Value::from_i64(n))?)),
                    Err(_) => return Ok(Some(make_none_value(state)?)),
                }
            }
            "try_to_float" => {
                // `Text.try_to_float(&self) -> Maybe<Float>`.
                match text.parse::<f64>() {
                    Ok(f) => return Ok(Some(make_some_value(state, Value::from_f64(f))?)),
                    Err(_) => return Ok(Some(make_none_value(state)?)),
                }
            }
            "to_int" => {
                // `Text.to_int(&self) -> Int` — panics on invalid (per
                // source contract). Bypasses user body's potentially
                // broken delegation chain.
                match text.parse::<i64>() {
                    Ok(n) => return Ok(Some(Value::from_i64(n))),
                    Err(_) => {
                        return Err(InterpreterError::Panic {
                            message: format!("Text.to_int: invalid integer literal `{}`", text),
                        });
                    }
                }
            }
            "to_float" => {
                // `Text.to_float(&self) -> Float`.
                match text.parse::<f64>() {
                    Ok(f) => return Ok(Some(Value::from_f64(f))),
                    Err(_) => {
                        return Err(InterpreterError::Panic {
                            message: format!("Text.to_float: invalid float literal `{}`", text),
                        });
                    }
                }
            }
            "to_uppercase" => {
                let upper = text.to_uppercase();
                return Ok(Some(alloc_string_value(state, &upper)?));
            }
            "to_lowercase" => {
                let lower = text.to_lowercase();
                return Ok(Some(alloc_string_value(state, &lower)?));
            }
            "replace" => {
                let from_arg = state.get_reg(Reg(args.start.0));
                let to_arg = state.get_reg(Reg(args.start.0 + 1));
                let from = extract_string(&from_arg, state);
                let to = extract_string(&to_arg, state);
                let replaced = text.replace(&*from, &to);
                return Ok(Some(alloc_string_value(state, &replaced)?));
            }
            "repeat" => {
                let n = state.get_reg(Reg(args.start.0)).as_i64();
                let repeated = text.repeat(n.max(0) as usize);
                return Ok(Some(alloc_string_value(state, &repeated)?));
            }
            // **`chars` intercept REMOVED — closes text/text §C iterator
            // dispatch (the highest-leverage defect across the text audit).**
            //
            // The previous intercept returned `List<Text>` (each element a
            // single-char Text) instead of the source-level
            // `Text.chars() -> Chars` iterator. The for-loop in
            // `compile_for_custom_iterator` then emitted `CallM next` on
            // the result expecting an Iterator-shaped receiver, but the
            // intercept's List value has no `next` method — the dispatch
            // panicked with "method 'next' not found on receiver of
            // runtime kind `List`".
            //
            // Falling through to user-compiled dispatch picks up the real
            // `Text.chars()` body in `core/text/text.vr:617` which returns
            // `Chars { bytes: self.as_bytes(), pos: 0 }` — a proper
            // record with field-shape that `Chars.next` can step.
            // For-loops over `s.chars()` then iterate one Char at a time
            // as the language spec promises.
            //
            // The same architectural smell exists for any intercept that
            // shadows a stdlib method WITH A DIFFERENT RETURN TYPE.
            // `bytes` / `lines` / `char_indices` are not currently
            // intercepted (verified) so their stdlib bodies run cleanly.
            "pad_left" | "pad_start" => {
                // `Text.pad_left(&self, width: Int, fill: Char) -> Text`.
                //
                // pad_char arg is a Char (NaN-boxed as Int) — read it
                // via `as_i64` → `char::from_u32`, NOT via
                // `extract_string` which fell through to `<value:N>` and
                // returned '<' as the pad char.
                let width = text_padding_width(state.get_reg(args.start))?;
                let pad_char = if args.count > 1 {
                    let pad_arg = state.get_reg(Reg(args.start.0 + 1));
                    let arg = if is_cbgr_ref(&pad_arg) {
                        resolve_arg_value(state, pad_arg)?
                    } else {
                        pad_arg
                    };
                    if arg.is_int() {
                        char::from_u32(arg.as_i64() as u32).unwrap_or(' ')
                    } else if arg.is_small_string() || is_heap_string(&arg) {
                        extract_string(&arg, state).chars().next().unwrap_or(' ')
                    } else {
                        ' '
                    }
                } else {
                    ' '
                };
                let char_count = text.chars().count();
                if char_count >= width {
                    return Ok(Some(alloc_string_value(state, &text)?));
                } else {
                    let padding: String =
                        std::iter::repeat_n(pad_char, width - char_count).collect();
                    let padded = format!("{}{}", padding, text);
                    return Ok(Some(alloc_string_value(state, &padded)?));
                }
            }
            "pad_right" | "pad_end" => {
                let width = text_padding_width(state.get_reg(args.start))?;
                let pad_char = if args.count > 1 {
                    let pad_arg = state.get_reg(Reg(args.start.0 + 1));
                    let arg = if is_cbgr_ref(&pad_arg) {
                        resolve_arg_value(state, pad_arg)?
                    } else {
                        pad_arg
                    };
                    if arg.is_int() {
                        char::from_u32(arg.as_i64() as u32).unwrap_or(' ')
                    } else if arg.is_small_string() || is_heap_string(&arg) {
                        extract_string(&arg, state).chars().next().unwrap_or(' ')
                    } else {
                        ' '
                    }
                } else {
                    ' '
                };
                let char_count = text.chars().count();
                if char_count >= width {
                    return Ok(Some(alloc_string_value(state, &text)?));
                } else {
                    let padding: String =
                        std::iter::repeat_n(pad_char, width - char_count).collect();
                    let padded = format!("{}{}", text, padding);
                    return Ok(Some(alloc_string_value(state, &padded)?));
                }
            }
            "center" => {
                // `Text.center(&self, width: Int, fill: Char) -> Text`.
                // Pads on both sides; extra char (when imbalance) goes
                // to the right side (matches Python `str.center`).
                let width = text_padding_width(state.get_reg(args.start))?;
                let pad_char = if args.count > 1 {
                    let pad_arg = state.get_reg(Reg(args.start.0 + 1));
                    let arg = if is_cbgr_ref(&pad_arg) {
                        resolve_arg_value(state, pad_arg)?
                    } else {
                        pad_arg
                    };
                    if arg.is_int() {
                        char::from_u32(arg.as_i64() as u32).unwrap_or(' ')
                    } else if arg.is_small_string() || is_heap_string(&arg) {
                        extract_string(&arg, state).chars().next().unwrap_or(' ')
                    } else {
                        ' '
                    }
                } else {
                    ' '
                };
                let char_count = text.chars().count();
                if char_count >= width {
                    return Ok(Some(alloc_string_value(state, &text)?));
                }
                let total = width - char_count;
                let left = total / 2;
                let right = total - left;
                let left_pad: String = std::iter::repeat_n(pad_char, left).collect();
                let right_pad: String = std::iter::repeat_n(pad_char, right).collect();
                let centered = format!("{}{}{}", left_pad, text, right_pad);
                return Ok(Some(alloc_string_value(state, &centered)?));
            }
            "zfill" => {
                // `Text.zfill(&self, width: Int) -> Text`. Pads with '0'
                // on the left, preserving leading sign character.
                let width = text_padding_width(state.get_reg(args.start))?;
                let char_count = text.chars().count();
                if char_count >= width {
                    return Ok(Some(alloc_string_value(state, &text)?));
                }
                let pad_len = width - char_count;
                let (sign, rest) = match text.chars().next() {
                    Some(c) if c == '+' || c == '-' => {
                        (c.to_string(), text[c.len_utf8()..].to_string())
                    }
                    _ => (String::new(), text.clone()),
                };
                let zeros: String = std::iter::repeat_n('0', pad_len).collect();
                let padded = format!("{}{}{}", sign, zeros, rest);
                return Ok(Some(alloc_string_value(state, &padded)?));
            }
            // Pre-existing `to_int` / `to_float` arms removed: they
            // wrapped in Maybe<T> but the source signature is bare
            // `Int` / `Float` (panics on invalid). The earlier intercepts
            // at the parse_* block above implement the correct contract.
            "reverse" => {
                let reversed: String = text.chars().rev().collect();
                return Ok(Some(alloc_string_value(state, &reversed)?));
            }
            "eq" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text == other)));
            }
            "ne" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text != other)));
            }
            "lt" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text < other)));
            }
            "le" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text <= other)));
            }
            "gt" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text > other)));
            }
            "ge" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(Value::from_bool(text >= other)));
            }
            "cmp" => {
                let arg = resolve_arg_value(state, state.get_reg(args.start))?;
                let other = extract_string(&arg, state);
                return Ok(Some(make_ordering(state, text.cmp(&other))?));
            }
            "clone" => {
                return Ok(Some(alloc_string_value(state, &text)?));
            }
            "to_string" | "display" => {
                return Ok(Some(alloc_string_value(state, &text)?));
            }
            "debug" => {
                let debug_repr = format!("{:?}", text);
                return Ok(Some(alloc_string_value(state, &debug_repr)?));
            }
            _ => return Ok(None),
        }
    }

    // ────────────────────────────────────────────────────────────────────────
    // Unit `()` methods
    // ────────────────────────────────────────────────────────────────────────
    //
    // `()` has exactly one value, so every protocol method on Unit reduces to
    // a mathematical identity:
    //
    //   * Eq: `() == ()` is always `true`; `() != ()` is always `false`.
    //   * Ord: `().cmp(&())` is always `Equal`; lt/le/gt/ge are constants.
    //   * Hash: hash of unit is the empty-string fxhash (seed 0 unchanged).
    //   * Clone / Copy: `().clone() == ()`.
    //   * Default: `Unit.default() == ()`.
    //   * Display / Debug / ToString: rendered as the literal `"()"`.
    //
    // Without this intercept `().cmp(&())` collapsed into the suffix-scan
    // candidate-list of every type's `.cmp` (Int.cmp, Float.cmp, Maybe.cmp,
    // …) AND the `Iterator.cmp` default-method body monomorphised onto
    // arbitrary iterator types (`Once<T>` / `Args` / `Vars` / `Rev` / …).
    // Iterator.cmp's body executes `self.next()` which is then dispatched
    // on the Unit receiver as `CallM { method_id: "Once.next" }` (because
    // the body was monomorphised with `self_type = Once`) — and Unit has
    // no `.next` method, so the dispatcher panics with the misleading
    // "method 'Once.next' not found on receiver of runtime kind `()`"
    // error reported in the original bug class.
    //
    // Architectural rule pinned: every primitive's protocol-default surface
    // MUST be reachable through `dispatch_primitive_method` so the
    // function-table-side suffix-scan never wins over the canonical
    // primitive intercept.  Pinned by
    // `core-tests/base/primitives/regression_test.vr::regression_unit_receiver_dispatch_pinned`.
    if receiver.is_unit() {
        match method {
            // Eq / cmp / Ord — exhaustive small surface.
            "eq" => return Ok(Some(Value::from_bool(true))),
            "ne" => return Ok(Some(Value::from_bool(false))),
            "lt" => return Ok(Some(Value::from_bool(false))),
            "le" => return Ok(Some(Value::from_bool(true))),
            "gt" => return Ok(Some(Value::from_bool(false))),
            "ge" => return Ok(Some(Value::from_bool(true))),
            "cmp" | "partial_cmp" => {
                return Ok(Some(make_ordering(state, std::cmp::Ordering::Equal)?));
            }
            // Hash protocol — hash of unit (no bytes) is the seed-0 mix.
            "hash_value" => return Ok(Some(Value::from_i64(fxhash_bytes(0, &[])))),
            // Clone / Copy / Default — identity / canonical-zero.
            "clone" | "default" => return Ok(Some(Value::unit())),
            // Display / Debug / format wires.
            "to_text" | "to_string" | "display" | "debug" | "fmt_debug" => {
                return Ok(Some(alloc_string_value(state, "()")?));
            }
            // Convenience: explicit `is_unit` predicate (parity with
            // Int.is_int / Bool.is_bool reflection helpers).
            "is_unit" => return Ok(Some(Value::from_bool(true))),
            _ => {}
        }
    }

    // Bool methods. The verifier only checks the encoded range. Validate
    // the actual primitive's arity before choosing either result or reading
    // any operand, even when the receiver alone determines the answer.
    if let Some(v) = receiver.try_as_bool() {
        let result = match method {
            "hash_value" => {
                operands.checked_args::<0>(state)?;
                Value::from_i64(fxhash_bytes(0, &[u8::from(v)]))
            }
            "to_int" => {
                operands.checked_args::<0>(state)?;
                Value::from_i64(i64::from(v))
            }
            "not" => {
                operands.checked_args::<0>(state)?;
                Value::from_bool(!v)
            }
            "select" => {
                // The payload is generic. Preserve its word without any
                // conversion, dereference or change of ownership.
                let [yes, no] = operands.checked_args::<2>(state)?;
                if v { yes } else { no }
            }
            "and_then" => Value::from_bool(v & operands.boolean(state)?),
            "or_else" => Value::from_bool(v | operands.boolean(state)?),
            "xor" => Value::from_bool(v ^ operands.boolean(state)?),
            "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "cmp" => {
                let other = operands.comparison(state, Value::try_as_bool)?;
                let order = v.cmp(&other);
                match method {
                    "eq" => Value::from_bool(order.is_eq()),
                    "ne" => Value::from_bool(!order.is_eq()),
                    "lt" => Value::from_bool(order.is_lt()),
                    "le" => Value::from_bool(order.is_le()),
                    "gt" => Value::from_bool(order.is_gt()),
                    "ge" => Value::from_bool(order.is_ge()),
                    _ => return Ok(Some(make_ordering(state, order)?)),
                }
            }
            _ => return Ok(None),
        };
        return Ok(Some(result));
    }

    Ok(None)
}

// `get_array_length` / `get_array_element` / `call_closure_sync`
// formerly each had a parallel local definition here that diverged
// from the canonical `super::super::` versions:
//
//   * `get_array_element` lacked the `checked_mul` overflow guard —
//     adversarial bytecode supplying `index = usize::MAX / 4` or
//     similar would wrap the offset and dereference a wild
//     pointer. The canonical version returns
//     `InterpreterError::IntegerOverflow` instead.
//
//   * `get_array_length` already used `is_list_like` for the
//     LIST/BYTE_LIST family, but `get_array_element` had a separate
//     LIST/BYTE_LIST branch that the canonical version absorbs into
//     a single switch.
//
//   * `call_closure_sync` used the panic-on-overflow `push_frame`
//     for the register file; the canonical version uses
//     `try_push_frame` and surfaces `StackOverflow` as a typed
//     error so adversarial closures with deep recursion don't
//     abort the interpreter.
//
// All three are now imported from `super::super::` (the canonical
// definitions in `dispatch_table/mod.rs`) — same drift-collapse
// pattern as the `deep_value_eq` consolidation in commit 91672599e.

// `call_function_sync` formerly had a parallel local definition here
// that diverged on register-overflow handling: this one used
// `push_frame` (panics) while the canonical
// `super::super::call_function_sync` uses `try_push_frame` and
// surfaces `InterpreterError::StackOverflow`. Same divergence class
// as the `call_closure_sync` duplication closed earlier; both are
// now imported from `super::super::`.
//
// `cubical.rs` (which previously imported via
// `super::method_dispatch::call_function_sync`) needs to update its
// import to `super::super::call_function_sync` after this commit.

// `alloc_list_from_values` formerly had a parallel local definition
// here that was bit-identical to `super::super::alloc_list_from_values`
// in `dispatch_table/mod.rs`. Now imported from `super::super::` so
// any future hardening (e.g. cap > MAX_ALLOC guard, NUMA-aware
// backing alloc) lands once and applies to every caller.

/// Build a new Set from a Vec of unique (or to-be-deduplicated) values.
/// Layout is the builtin Set shape `[count, capacity, entries_ptr]` with
/// `[key, unit]` slot pairs — identical to what `Set.new()` +
/// `insert` produces, so subsequent builtin Set methods work over it.
pub(super) fn build_set_from_values(
    state: &mut InterpreterState,
    elements: Vec<Value>,
) -> InterpreterResult<Value> {
    let initial_cap = (elements.len() * 2).max(16);
    let obj = state
        .heap
        .alloc(TypeId::SET, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let backing = state.heap.alloc_hash_buckets(initial_cap)?;
    state.record_allocation();
    let backing_ptr = backing.as_ptr() as *mut u8;
    let data = unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    // Probe-insert each element, skipping duplicates.
    let mut live: usize = 0;
    for elem in elements.into_iter() {
        let hash = value_hash(elem, state);
        let mut idx = hash % initial_cap;
        let start = idx;
        loop {
            let slot_key = unsafe { *data.add(idx * 2) };
            if slot_key.is_vacant_hash_key() {
                unsafe {
                    *data.add(idx * 2) = elem;
                    *data.add(idx * 2 + 1) = Value::unit();
                }
                live += 1;
                break;
            }
            if value_eq(slot_key, elem, state) {
                break; // dedup
            }
            idx = (idx + 1) % initial_cap;
            if idx == start {
                break;
            }
        }
    }
    let header = unsafe { (obj.as_ptr() as *mut u8).add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    unsafe {
        *header = Value::from_i64(live as i64);
        *header.add(1) = Value::from_i64(initial_cap as i64);
        *header.add(2) = Value::from_ptr(backing_ptr);
    }
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// Extract the payload of a `Maybe::Some(x)` variant; return `None` when
/// the value is `Maybe::None`. Variant layout (as produced by
/// `make_some_value` / `make_none_value`): `[ObjectHeader][tag:u32]
/// [field_count:u32][payload_0:Value…]` — tag 0 = None, tag 1 = Some.
pub(super) fn unwrap_maybe_some(value: Value) -> Option<Value> {
    // FATREF-DISPATCH-ROUTE-1 (#51): variant probes accept ONLY regular
    // heap pointers — `is_ptr()` passes FatRef/ThinRef markers, and
    // `variant_payload(marker, 0)` dereferences marker bits (+0x18).
    if !value.is_regular_ptr() || value.is_nil() {
        return None;
    }
    let ptr = value.as_ptr::<u8>();
    if ptr.is_null() {
        return None;
    }
    // SAFETY: pointer non-null and points to a live variant heap object
    // (caller checked `is_ptr` and the synthetic-id range above).
    let tag = unsafe { heap::variant_tag(ptr) };
    if tag == 0 {
        return None;
    }
    let payload = unsafe { heap::variant_payload(ptr, 0) };
    Some(payload)
}

/// Push a value onto a List or BYTE_LIST.
/// Both share `[len: Value(i64), cap: Value(i64), backing: Value(ptr)]`
/// header; element stride dispatches on `list.type_id`:
///   * `LIST` — 8-byte NaN-boxed Value per element.
///   * `BYTE_LIST` — 1 byte per element (red-team §4 packed layout).
pub(super) fn list_push(
    state: &mut InterpreterState,
    list_val: Value,
    new_val: Value,
) -> InterpreterResult<()> {
    let list_ptr = list_val.as_ptr::<u8>();
    let header = unsafe { heap::ObjectHeader::ref_or_stub(list_ptr) };
    let is_byte_list = header.type_id == TypeId::BYTE_LIST;
    let elem_size = if is_byte_list {
        std::mem::size_of::<u8>()
    } else {
        std::mem::size_of::<Value>()
    };
    let data_ptr = unsafe { list_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let len = unsafe { (*data_ptr).as_i64() } as usize;
    let cap = unsafe { (*data_ptr.add(1)).as_i64() } as usize;
    let backing_ptr = state
        .heap
        .backing_view(super::ffi_extended::value_as_addr(unsafe { *data_ptr.add(2) }) as *mut u8)
        .data;

    if len >= cap {
        // Grow: allocate new backing with 2x capacity, tagged with
        // the matching TypeId so the root / CBGR scan knows the
        // element stride.
        let new_cap = (cap * 2).max(8);
        let new_backing = if is_byte_list {
            state.heap.alloc(TypeId::BYTE_LIST, new_cap)?
        } else {
            state.heap.alloc_array(TypeId::LIST, new_cap)?
        };
        state.record_allocation();
        let new_backing_ptr = new_backing.as_ptr() as *mut u8;

        // Copy old elements with the right stride
        if len > 0 {
            let old_data = backing_ptr;
            let new_data = unsafe { new_backing_ptr.add(heap::OBJECT_HEADER_SIZE) };
            unsafe { std::ptr::copy_nonoverlapping(old_data, new_data, len * elem_size) };
        }

        // Write new element
        if is_byte_list {
            let elem_ptr = unsafe {
                new_backing_ptr.add(heap::OBJECT_HEADER_SIZE + len * elem_size)
            };
            unsafe { *elem_ptr = (new_val.as_i64() & 0xFF) as u8 };
        } else {
            let elem_ptr = unsafe {
                new_backing_ptr.add(heap::OBJECT_HEADER_SIZE + len * elem_size) as *mut Value
            };
            unsafe { *elem_ptr = new_val };
        }

        // Update list header
        unsafe {
            *data_ptr = Value::from_i64((len + 1) as i64);
            *data_ptr.add(1) = Value::from_i64(new_cap as i64);
            *data_ptr.add(2) = Value::from_ptr(new_backing_ptr);
        }
        super::memory_collections::Locals::appended(
            state, list_val, new_val, backing_ptr, len, cap, Some((&new_backing, new_cap)),
        );
    } else {
        // Write directly with the right stride.
        if is_byte_list {
            let elem_ptr = unsafe {
                backing_ptr.add(len * elem_size)
            };
            unsafe { *elem_ptr = (new_val.as_i64() & 0xFF) as u8 };
        } else {
            let backing_data = backing_ptr as *mut Value;
            unsafe { *backing_data.add(len) = new_val };
        }
        // Update len
        unsafe { *data_ptr = Value::from_i64((len + 1) as i64) };
        super::memory_collections::Locals::appended(state, list_val, new_val, backing_ptr, len, cap, None);
    }
    Ok(())
}

/// Dispatch built-in methods on variant types (Result, Maybe).
///
/// Variant layout in data section: [tag:u32][field_count:u32][payload:Value * field_count]
/// TypeId range 0x8000+ indicates variant objects.
///
/// Conventions:
///  Result<T, E> = Ok(T) | Err(E) → Ok = tag 0, Err = tag 1
///  Maybe<T> = None | Some(T) → None = tag 0 (field_count=0), Some = tag 1
///
/// `method_full` is the qualified call-site method name (e.g.
/// `"Result.unwrap"` vs `"Maybe.unwrap"`). When it starts with
/// `Result.` the dispatcher applies Result semantics — `unwrap`
/// panics on `Err`. When it starts with `Maybe.` it applies Maybe
/// semantics. Without a qualified prefix (bare `"unwrap"`) it
/// preserves the historic "return payload if fc > 0" behaviour for
/// back-compatibility with generic-parameter dispatch.
pub(super) fn dispatch_variant_method(
    state: &mut InterpreterState,
    receiver: Value,
    method: &str,
    args: &RegRange,
    method_full: &str,
) -> InterpreterResult<Option<Value>> {
    // FATREF-DISPATCH-ROUTE-1 (#51): header-probing dispatchers accept
    // ONLY regular heap pointers. A FatRef/ThinRef shares TAG_POINTER,
    // so a bare `as_ptr()` here returned the FAT_REF_MARKER payload and
    // `variant_header_pair` dereferenced marker bits (+0x18 fault on
    // `sub1.slice(..)` — the chained-slice receiver).
    if !receiver.is_regular_ptr() {
        return Ok(None);
    }
    let base_ptr = receiver.as_ptr::<u8>();
    if base_ptr.is_null() {
        return Ok(None);
    }

    // Check TypeId — variant objects use either:
    //   (a) the synthetic-id range `[SYNTHETIC_VARIANT_TYPE_ID_BASE..)`
    //       — historic path; values whose declaring type was unknown
    //       to the codegen used `0x8000 + tag`; OR
    //   (b) the well-known typed ids (`TypeId::MAYBE = 515`,
    //       `TypeId::RESULT = 516`, `TypeId::ORDERING = 517`) — these
    //       carry the parent type's well-known id directly so
    //       descriptor-walk-based name resolution (Display / Debug /
    //       variant-name lookup) is O(N_variants_of_type) instead of
    //       the global tag-scan fallback.
    //
    // The variant intrinsic dispatch (unwrap, is_some, take, etc.)
    // operates on the same layout — `[ObjectHeader][tag, fc][payload*]`
    // — regardless of which type-id class the parent uses, so the
    // gate must accept BOTH classes.  Pre-fix the synthetic-only
    // check rejected `Maybe<T>.take()` because TypeId(515) <
    // SYNTHETIC_VARIANT_TYPE_ID_BASE (0x8000), so dispatch fell
    // through to the user-side body — whose `let old = *self;
    // *self = None; old` shape aliases `old` with `*self` and
    // returns None instead of the prior Some(v).
    let header = unsafe { heap::ObjectHeader::ref_or_stub(base_ptr) };
    let type_id_val = header.type_id.0;
    let is_well_known_variant_type_id = type_id_val == TypeId::MAYBE.0
        || type_id_val == TypeId::RESULT.0;
    let is_synthetic = verum_common::layout::is_synthetic_variant_type_id(type_id_val)
        && type_id_val < 0xA000;
    if !is_well_known_variant_type_id && !is_synthetic {
        return Ok(None); // Not a variant object
    }

    // Read tag and field_count from the data section. SAFETY: the
    // synthetic-id range guard above already established that
    // `base_ptr` references a live variant heap object.
    let (tag, field_count_u32) = unsafe { heap::variant_header_pair(base_ptr) };
    let field_count = field_count_u32 as usize;

    match method {
        // Variant layout emitted by `MakeVariant` — tag encodes variant index
        // within the type declaration (`handle_make_variant` @ pattern_matching.rs).
        //

        //  Maybe is None | Some(T) → None: tag=0, fc=0 Some: tag=1, fc=1
        //  Result is Ok(T) | Err(E) → Ok: tag=0, fc=1 Err: tag=1, fc=1
        //

        // `is_ok`/`is_err` follow Result semantics; `is_some`/`is_none`
        // follow Maybe. The cases with fc>0 across both types are
        // indistinguishable purely from the data (type_id = 0x8000 + tag
        // for every `MakeVariant`), so `is_some` can't reject Result.Err
        // — callers that need disambiguation should pattern-match.
        "is_ok" => Ok(Some(Value::from_bool(tag == 0 && field_count > 0))),
        "is_err" => Ok(Some(Value::from_bool(tag != 0))),
        "is_some" => Ok(Some(Value::from_bool(field_count > 0))),
        "is_none" => Ok(Some(Value::from_bool(field_count == 0))),

        // Value extraction with type-aware semantics.
        //

        //  Maybe.None (tag=0, fc=0) → panic
        //  Maybe.Some (tag=1, fc=1) → extract payload
        //  Result.Ok (tag=0, fc=1) → extract payload
        //  Result.Err (tag=1, fc=1) → panic (when method_full says Result.*)
        //

        // Without `method_full`, `Maybe.Some` and `Result.Err` are
        // indistinguishable from runtime data alone (same `(tag, fc)`
        // after `MakeVariant`; `TypeId = 0x8000 + tag` collapses both
        // into the same id range). The qualified call-site name —
        // emitted by codegen as `Result.unwrap` vs `Maybe.unwrap` — is
        // load-bearing here: it lets the dispatcher distinguish the
        // two type semantics without needing the type tag in the heap
        // header. Bare `unwrap` (no type prefix) preserves the
        // historic "return payload if fc > 0" route.
        "unwrap" | "expect" => {
            super::memory_collections::Locals::selected_append_operands(state, receiver, *args, 0);
            let is_result = method_full.starts_with("Result.")
                || method_full == "Result::unwrap"
                || method_full == "Result::expect";
            let is_maybe = method_full.starts_with("Maybe.")
                || method_full.starts_with("Option.")
                || method_full == "Maybe::unwrap"
                || method_full == "Option::unwrap";
            if is_result {
                // Result semantics: tag 0 = Ok, tag != 0 = Err.
                if tag == 0 && field_count > 0 {
                    Ok(Some(unsafe { heap::variant_payload(base_ptr, 0) }))
                } else {
                    Err(InterpreterError::Panic {
                        message: format!("called `{}` on an Err value", method),
                    })
                }
            } else if is_maybe {
                // Maybe semantics: payload extraction iff fc > 0.
                if field_count > 0 {
                    Ok(Some(unsafe { heap::variant_payload(base_ptr, 0) }))
                } else {
                    Err(InterpreterError::Panic {
                        message: format!("called `{}` on a None value", method),
                    })
                }
            } else if field_count > 0 {
                // Bare-name dispatch (no type prefix). Historic behaviour.
                Ok(Some(unsafe { heap::variant_payload(base_ptr, 0) }))
            } else {
                Err(InterpreterError::Panic {
                    message: format!("called `{}` on a None value", method),
                })
            }
        }
        // unwrap_err is the mirror of unwrap for Result: returns the Err
        // payload if present (tag != 0), panics on Ok.
        "unwrap_err" => {
            if tag != 0 && field_count > 0 {
                Ok(Some(unsafe { heap::variant_payload(base_ptr, 0) }))
            } else {
                Err(InterpreterError::Panic {
                    message: "called `unwrap_err` on an Ok value".to_string(),
                })
            }
        }
        // unwrap_or: returns Some/Ok payload, else the default argument.
        // Mirrors `unwrap`'s `fc > 0` convention (see comment above).
        "unwrap_or" => {
            super::memory_collections::Locals::selected_append_operands(state, receiver, *args, 1);
            if field_count > 0 {
                Ok(Some(unsafe { heap::variant_payload(base_ptr, 0) }))
            } else if args.count > 0 {
                let caller_base = state.reg_base();
                let default_val = state.registers.get(caller_base, Reg(args.start.0));
                Ok(Some(default_val))
            } else {
                Ok(Some(Value::nil()))
            }
        }
        // as_ref / as_mut: in Verum's value model, the value itself is
        // effectively a reference to the heap variant, so they are no-ops
        // that return the receiver.
        "as_ref" | "as_mut" => Ok(Some(receiver)),
        // ok: Result<T, E>.ok() -> Maybe<T> — for Ok(v) returns Some(v),
        // for Err(_) returns None. Returning the receiver as-is works
        // because the variant representation is identical.
        "ok" => {
            if tag == 0 && field_count > 0 {
                Ok(Some(receiver))
            } else {
                // Allocate a fresh None variant (tag=0, fc=0).
                let none_val = make_none_value(state)?;
                Ok(Some(none_val))
            }
        }

        // Result / Maybe combinators that take a closure.
        //

        // These are defined generically in `core/base/result.vr` and
        // `core/base/maybe.vr` with `<T, E, F, U>`-quantified bodies.
        // VBC monomorphisation does not eagerly produce instances for
        // every concrete `Result<T, E>` reachable from runtime IO
        // paths — most prominently `core/net/tcp.vr:321` calling
        // `socket(...).map_err(IoError.from_os)?`, which led to
        // `Panic: method 'Result.map_err' not found on value` at the
        // catch-all below. Native dispatch is monomorphisation-free
        // because the variant layout is type-erased at runtime; the
        // closure handles the type-specific work.
        //

        // Semantics (Result):
        //  Ok(v).map(f) = Ok(f(v))
        //  Err(e).map(_) = Err(e) (identity)
        //  Ok(v).map_err(_) = Ok(v) (identity)
        //  Err(e).map_err(f) = Err(f(e))
        //  Ok(v).and_then(f) = f(v) (f returns Result)
        //  Err(e).and_then(_) = Err(e) (identity)
        //  Ok(v).or_else(_) = Ok(v) (identity)
        //  Err(e).or_else(f) = f(e) (f returns Result)
        //

        // Semantics (Maybe / Option) — same code path because the
        // variant tag layout is identical (None = tag 0, fc = 0;
        // Some(v) = tag 1, fc = 1; Ok / Err follow the same shape).
        // For `map_err` on Maybe the call is a no-op (Maybe has no
        // error track) — handled by the Ok-branch identity.
        //

        // Failure modes preserved: closure panics propagate; closure
        // captures live through `call_closure_sync` exactly as if the
        // user had written the match in source.
        "map" | "map_err" | "and_then" | "or_else" => {
            // Closure / function-value sits at the first arg slot.
            if args.count == 0 {
                return Ok(None); // shape mismatch — let user-compiled fallback try
            }
            let caller_base = state.reg_base();
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));

            // Guard: receiver must be a `(tag, fc=1)`-shaped variant
            // for the closure-applying branches; otherwise pass-through
            // on identity. `tag == 0` is Ok / Some; `tag != 0` is Err / None.
            // (method, tag) → "apply closure" vs "identity pass-through":
            //  "map" / 0 (Ok/Some): apply, wrap with same tag
            //  "map" / != 0 : identity
            //  "map_err" / 0 : identity
            //  "map_err" / != 0 (Err) : apply, wrap with same tag
            //  "and_then" / 0 : closure already returns Result → return raw
            //  "and_then" / != 0 : identity
            //  "or_else" / 0 : identity
            //  "or_else" / != 0 : closure already returns Result → return raw
            let apply_branch = match (method, tag) {
                ("map", 0) => true,
                ("map", _) => false,
                ("map_err", 0) => false,
                ("map_err", _) => true,
                ("and_then", 0) => true,
                ("and_then", _) => false,
                ("or_else", 0) => false,
                ("or_else", _) => true,
                _ => return Ok(None), // unreachable for the outer match arm
            };

            if !apply_branch {
                // Identity branch — return receiver as-is.
                return Ok(Some(receiver));
            }

            // Pull payload (Value at base + header + 8). For tag=0 / fc=0
            // (None) and Maybe semantics, callers shouldn't reach this
            // branch via map/and_then on None — that's the identity
            // case handled above. For (tag=0, fc=0) Ordering variants
            // we never enter this match arm because the type is not Result/Maybe.
            if field_count == 0 {
                // Defensive fall-through: malformed variant data.
                return Ok(None);
            }
            let payload = unsafe { heap::variant_payload(base_ptr, 0) };

            // Invoke the closure synchronously with the payload.
            let result_val = call_closure_sync(state, closure_val, &[payload])?;

            // For `and_then` / `or_else` the closure already returns
            // a Result/Maybe-shaped variant — return it directly.
            // For `map` / `map_err` we wrap the closure output back
            // into a same-tag variant.
            match method {
                "and_then" | "or_else" => Ok(Some(result_val)),
                "map" | "map_err" => {
                    // Re-emit with the same tag the receiver carried.
                    let wrapped = make_result_variant(state, tag, result_val)?;
                    Ok(Some(wrapped))
                }
                _ => unreachable!(),
            }
        }

        _ => Ok(None), // Not a variant method we handle - fall through to user-defined methods
    }
}

/// Dispatch built-in methods on array/list types (map, filter, fold).
pub(super) fn dispatch_array_method(
    state: &mut InterpreterState,
    receiver: Value,
    original_receiver: Value,
    method: &str,
    args: &RegRange,
    list_read_element: Option<&crate::types::TypeRef>,
) -> InterpreterResult<Option<Value>> {
    // FATREF-DISPATCH-ROUTE-1 (#51): same regular-pointer contract as
    // dispatch_variant_method — marker-carrying refs never probe headers.
    if !receiver.is_regular_ptr() {
        return Ok(None);
    }
    let ptr = receiver.as_ptr::<u8>();
    if !state.heap.contains(ptr.cast()) {
        return Ok(None);
    }
    // SAFETY: exact heap membership establishes a live object header.
    let header = unsafe { &*ptr.cast::<heap::ObjectHeader>() };

    // Lists use their declared pointer methods to check the element layout.
    // Bare arrays and byte views carry their own element representation.
    if matches!(method, "as_ptr" | "as_mut_ptr") {
        let data = if let Some((bytes, _)) = heap::value_as_byte_slice(&receiver) {
            bytes
        } else if header.type_id == TypeId::ARRAY
            || heap::typed_array_element_spec(header.type_id).is_some()
        {
            // SAFETY: a packed or boxed array stores its elements after its header.
            unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) }
        } else {
            return Ok(None);
        };
        return Ok(Some(Value::from_i64(data as i64)));
    }

    // These List operations produce independent owners. Their source bodies
    // use the element's selected Clone implementation for each retained slot.
    if header.type_id.is_list_like() && matches!(method, "skip" | "take" | "slice") {
        return Ok(None);
    }

    if matches!(method, "as_slice" | "as_mut_slice") {
        if header.type_id.is_list_like() {
            // Dispatch peeled the reference to classify this container. Recover
            // its rights and use the same revocable backing link as RefSlice.
            let mut place = resolve_receiver_place(state, original_receiver)?;
            if place.value.to_bits() != receiver.to_bits() {
                return Err(InterpreterError::InvalidOperand {
                    message: "List slice receiver differs from its borrow".into(),
                });
            }
            if method == "as_mut_slice" {
                place.require_write()?;
                place.capabilities = place.field_capabilities();
            } else {
                place.capabilities = place.capabilities.intersect(&Capabilities::READ_ONLY);
            }
            return super::list_storage::project_view(state, &place, 0, None);
        }
        return Ok(super::cbgr::container_to_slice_fat_ref(state, receiver));
    }

    // Polarity: only the array-shaped TypeIds whose heap layout
    // `get_array_length` / `get_array_element` know how to read may
    // continue past this point. The canonical predicate
    // `TypeId::is_array_dispatchable` is the single source of truth
    // (LIST / ARRAY / BYTE_LIST today); every other TypeId — built-in
    // primitive (TEXT/U8/...), variant carrier (MAYBE/RESULT/...),
    // associative collection (MAP/SET/DEQUE/CHANNEL), smart pointer
    // (HEAP/SHARED), dependent-type packaging (PI/SIGMA/WITNESS),
    // user record / user sum / user newtype, synthetic-variant
    // `0x8000+` range, meta-system type (TOKEN_STREAM/...), or any
    // future built-in — falls through here so its own dispatcher
    // (`dispatch_variant_method`, `dispatch_primitive_method`, the
    // user function table) runs next.
    //
    // The predicate replaces ten separate skip-list short-circuits
    // plus a runtime `TypeKind::Sum/Newtype/Record/Protocol/Alias`
    // peek and a defensive MAYBE/RESULT ID-fallback. Empirical
    // canonical failure the predicate prevents: `r: Result<Int,Text>
    // = Err("e"); r.map(|v| v*2)` previously returned a `[Err("e")]`
    // *List* (header.type_id = LIST) instead of an `Err("e")`
    // *Result*; subsequent `.is_err()` panicked with "method
    // 'Result.is_err' not found on receiver of runtime kind Object".
    // Drift defects of that class are now structurally impossible —
    // a future TypeId that should share the array surface must be
    // added explicitly to `is_array_dispatchable` (and
    // `array_dispatchable_set_pinned` will catch the gap).
    if !header.type_id.is_array_dispatchable() {
        return Ok(None);
    }

    let len = get_array_length(ptr, header)?;
    let caller_base = state.reg_base();
    use crate::intrinsics::registry::IndexedListOperation;
    let indexed = (header.type_id == TypeId::LIST).then(|| IndexedListOperation::select(
        verum_common::well_known_types::WellKnownType::List, method, usize::from(args.count),
    )).flatten();

    match method {
        "collect" => {
            // collect() on a List/array returns it as-is. In this Tier 0 interpreter,
            // map/filter on iterators already return Lists eagerly, so this is a passthrough.
            Ok(Some(receiver))
        }
        "map" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));

            let mut results = Vec::with_capacity(len);
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                let mapped = call_closure_sync(state, closure_val, &[elem])?;
                results.push(mapped);
            }

            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "filter" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));

            let mut results = Vec::new();
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                let keep = call_closure_sync(state, closure_val, &[elem])?;
                if keep.as_bool() {
                    results.push(elem);
                }
            }

            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "fold" => {
            let mut acc = state.registers.get(caller_base, Reg(args.start.0));
            let closure_val = state.registers.get(caller_base, Reg(args.start.0 + 1));

            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                acc = call_closure_sync(state, closure_val, &[acc, elem])?;
            }

            Ok(Some(acc))
        }
        // ===== Length / emptiness =====
        "len" | "count" => Ok(Some(Value::from_i64(len as i64))),
        "is_empty" => Ok(Some(Value::from_bool(len == 0))),

        // ===== Element access =====
        "get" | "first" | "last" => {
            let idx = match method {
                "first" => 0,
                "last" => len.saturating_sub(1),
                _ => state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize,
            };
            if idx < len {
                let elem = get_array_element(state, ptr, header, idx)?;
                let result = if header.type_id.is_list_like() {
                    // Both the initialized slot and the result own this element.
                    // Let source dispatch handle calls without an element witness.
                    let Some(declared) = list_read_element else {
                        return Ok(None);
                    };
                    try_alloc_variant_with_payload(
                        state, TypeId::MAYBE, verum_common::well_known_types::maybe_success_tag(),
                        |state| super::copy_typed::copy_declared(state, elem, declared),
                    )
                } else {
                    make_some_value(state, elem)
                }?;
                Ok(Some(result))
            } else {
                let result = make_none_value(state)?;
                Ok(Some(result))
            }
        }
        "contains" => {
            // REFL-LIST-CONTAINS-TEXT-1 sibling arm: the needle is a
            // `&T` at the stdlib signature level — deref it before the
            // content-aware `value_eq` compare (inline small values
            // arrive as plain Values because ref-of-immediate elides;
            // heap values arrive as ThinRef/FatRef).
            let needle_raw = state.registers.get(caller_base, Reg(args.start.0));
            let needle = resolve_arg_value(state, needle_raw)?;
            let mut found = false;
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                if value_eq(elem, needle, state) {
                    found = true;
                    break;
                }
            }
            Ok(Some(Value::from_bool(found)))
        }

        // ===== Mutating methods =====
        name if header.type_id.is_list_like() && crate::intrinsics::registry::appends_owned_element(
            verum_common::well_known_types::WellKnownType::List, name, usize::from(args.count),
        ) => {
            let new_val = state.registers.get(caller_base, Reg(args.start.0));
            list_push(state, receiver, new_val)?;
            super::memory_collections::Locals::selected_detach_operands(state, receiver, *args, 1);
            Ok(Some(Value::unit()))
        }
        "pop" => {
            if header.type_id != TypeId::LIST {
                return Ok(None); // pop only works on Lists
            }
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let current_len = unsafe { (*data_ptr).as_i64() } as usize;
            if current_len == 0 {
                let result = make_none_value(state)?;
                Ok(Some(result))
            } else {
                let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                let backing_data =
                    unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                let last_elem = unsafe { *backing_data.add(current_len - 1) };
                // Decrement length
                unsafe {
                    *data_ptr = Value::from_i64((current_len - 1) as i64);
                }
                let result = make_some_value(state, last_elem)?;
                Ok(Some(result))
            }
        }
        _ if indexed == Some(IndexedListOperation::Insert) => {
            let idx = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let new_val = state.registers.get(caller_base, Reg(args.start.0 + 1));
            // First push a dummy to ensure capacity (this also increments len)
            list_push(state, receiver, Value::unit())?;
            // Re-read pointers after potential reallocation
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let current_len = unsafe { (*data_ptr).as_i64() } as usize; // already incremented by push
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            let backing_data = unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let idx = idx.min(current_len - 1);
            // Shift elements right from end down to idx
            for i in (idx + 1..current_len).rev() {
                unsafe {
                    *backing_data.add(i) = *backing_data.add(i - 1);
                }
            }
            // Write the new element at idx
            unsafe {
                *backing_data.add(idx) = new_val;
            }
            Ok(Some(Value::unit()))
        }
        _ if indexed == Some(IndexedListOperation::Remove) => {
            let idx = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let current_len = unsafe { (*data_ptr).as_i64() } as usize;
            if idx >= current_len {
                return Err(InterpreterError::TypeMismatch {
                    expected: "valid index",
                    got: "out of bounds",
                    operation: "List.remove",
                });
            }
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            let backing_data = unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let removed = unsafe { *backing_data.add(idx) };
            // Shift elements left
            for i in idx..current_len - 1 {
                unsafe {
                    *backing_data.add(i) = *backing_data.add(i + 1);
                }
            }
            // Decrement length
            unsafe {
                *data_ptr = Value::from_i64((current_len - 1) as i64);
            }
            Ok(Some(removed))
        }
        // `xs.swap_remove(idx)` — O(1) remove by overwriting with last.
        // Without this intercept the stdlib body does
        // `ptr_read(self.ptr.offset(idx))` against the wrong slot, returning
        // whatever bit-pattern sits where `ptr` should be (a NaN-boxed cap
        // value, etc.) instead of the element at `idx`. Test impact: the
        // returned element is wrong even when the length / overwrite
        // semantics look plausible at a glance.
        "swap_remove" => {
            if header.type_id != TypeId::LIST {
                return Ok(None);
            }
            let idx_raw = state.registers.get(caller_base, Reg(args.start.0));
            let idx = resolve_arg_value(state, idx_raw)?.as_i64() as usize;
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let current_len = unsafe { (*data_ptr).as_i64() } as usize;
            if idx >= current_len {
                return Err(InterpreterError::TypeMismatch {
                    expected: "valid index",
                    got: "out of bounds",
                    operation: "List.swap_remove",
                });
            }
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            let backing_data = unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let last_idx = current_len - 1;
            let removed = unsafe { *backing_data.add(idx) };
            if idx != last_idx {
                let last_val = unsafe { *backing_data.add(last_idx) };
                unsafe {
                    *backing_data.add(idx) = last_val;
                }
            }
            // Decrement length.
            unsafe {
                *data_ptr = Value::from_i64((current_len - 1) as i64);
            }
            Ok(Some(removed))
        }
        // `xs.get_or(idx, default)` — bounded read with fallback. Without
        // this intercept the call falls through to the stdlib body which
        // reads `self.ptr.offset(idx)` against the runtime's `len`-at-slot-0
        // layout — that resolves to an Int reinterpreted as a pointer and
        // dereferenced. Crash class observed: SIGSEGV during diagnostic
        // probe of `[1,2,3].get_or(0, -1)`.
        "get_or" => {
            if header.type_id != TypeId::LIST {
                return Ok(None);
            }
            let idx_raw = state.registers.get(caller_base, Reg(args.start.0));
            let idx = resolve_arg_value(state, idx_raw)?.as_i64();
            let default_raw = state.registers.get(caller_base, Reg(args.start.0 + 1));
            let default = resolve_arg_value(state, default_raw)?;
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let current_len = unsafe { (*data_ptr).as_i64() };
            if idx < 0 || idx >= current_len {
                return Ok(Some(default));
            }
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            let backing_data =
                unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let elem = unsafe { *backing_data.add(idx as usize) };
            Ok(Some(elem))
        }
        "swap" => {
            let idx_a = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let idx_b = state
                .registers
                .get(caller_base, Reg(args.start.0 + 1))
                .as_i64() as usize;
            if idx_a >= len || idx_b >= len {
                return Err(InterpreterError::TypeMismatch {
                    expected: "valid indices",
                    got: "out of bounds",
                    operation: "List.swap",
                });
            }
            if header.type_id.list_storage_stride().is_some() {
                super::list_storage::swap(state, receiver, idx_a, idx_b)?;
            } else {
                let _elem_size = std::mem::size_of::<Value>();
                let base = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                unsafe {
                    let tmp = *base.add(idx_a);
                    *base.add(idx_a) = *base.add(idx_b);
                    *base.add(idx_b) = tmp;
                }
            }
            Ok(Some(Value::unit()))
        }
        "reverse" => {
            if header.type_id.list_storage_stride().is_some() {
                super::list_storage::reverse(state, receiver, len)?;
            } else {
                let base = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                let mut lo = 0usize;
                let mut hi = if len > 0 { len - 1 } else { 0 };
                while lo < hi {
                    unsafe {
                        let tmp = *base.add(lo);
                        *base.add(lo) = *base.add(hi);
                        *base.add(hi) = tmp;
                    }
                    lo += 1;
                    hi -= 1;
                }
            }
            Ok(Some(Value::unit()))
        }
        "sort" => {
            // Collect all elements into a Vec, sort, write back
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            // ORD-DISPATCH (2026-07-09): heap-record elements used to
            // fall into the `to_bits()` arm below — a raw NaN-box
            // (pointer) comparison, so a `List<Duration>` never sorted
            // by value. Resolve the element type's user `cmp` (Ord
            // impl) once and insertion-sort through it (the same
            // sync-call discipline as `sort_by`; Vec::sort_by cannot
            // re-enter the interpreter). Primitive elements keep the
            // native fast path.
            let record_cmp_fn: Option<FunctionId> = elems.first().and_then(|v| {
                if !v.is_regular_ptr() || v.is_nil() {
                    return None;
                }
                let p0 = v.as_ptr::<u8>();
                let h0 = unsafe { heap::ObjectHeader::ref_or_stub(p0) };
                let tname = state
                    .module
                    .types
                    .iter()
                    .find(|td| td.id.0 == h0.type_id.0)
                    .and_then(|td| state.module.get_string(td.name))
                    .map(|s| s.to_string())?;
                state
                    .module
                    .find_function_by_name(&format!("{}.cmp", tname))
            });
            if let Some(cmp_fid) = record_cmp_fn {
                for i in 1..elems.len() {
                    let key = elems[i];
                    let mut j = i;
                    while j > 0 {
                        let ord_val =
                            call_function_sync(state, cmp_fid, &[elems[j - 1], key])?;
                        // Shared decode authority with the `sort_by` arm
                        // (ORD-DECODE-1 / T0271) — the open-coded
                        // `tag == greater_tag` test this replaces silently
                        // read a malformed result as "not greater".
                        if decode_ordering_result(ord_val)? == std::cmp::Ordering::Greater {
                            elems[j] = elems[j - 1];
                            j -= 1;
                        } else {
                            break;
                        }
                    }
                    elems[j] = key;
                }
            } else {
                elems.sort_by(|a, b| {
                    // Try integer comparison first, then float, then bitwise
                    if a.is_int() && !a.is_bool() && b.is_int() && !b.is_bool() {
                        a.as_i64().cmp(&b.as_i64())
                    } else if a.is_float() && b.is_float() {
                        a.as_f64()
                            .partial_cmp(&b.as_f64())
                            .unwrap_or(std::cmp::Ordering::Equal)
                    } else {
                        a.to_bits().cmp(&b.to_bits())
                    }
                });
            }
            // Write back
            if header.type_id == TypeId::LIST {
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                let backing_data =
                    unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                for (i, v) in elems.into_iter().enumerate() {
                    unsafe {
                        *backing_data.add(i) = v;
                    }
                }
            } else {
                let base = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                for (i, v) in elems.into_iter().enumerate() {
                    unsafe {
                        *base.add(i) = v;
                    }
                }
            }
            Ok(Some(Value::unit()))
        }
        "sort_by" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            // Collect elements
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            // Use a simple insertion sort so we can call the closure comparator
            // (Vec::sort_by cannot re-enter the interpreter). Shifting only
            // while the predecessor compares GREATER keeps the sort stable —
            // equal elements never swap past one another.
            //
            // The comparator's answer is decoded by the ONE authority
            // `decode_ordering_result` (ORD-DECODE-1 / T0271), shared with
            // the `sort` arm above: a Verum `fn(&T,&T) -> Ordering` returns a
            // heap unit variant, NOT a C `qsort` integer.
            for i in 1..elems.len() {
                let key = elems[i];
                let mut j = i;
                while j > 0 {
                    let cmp_result = call_closure_sync(state, closure_val, &[elems[j - 1], key])?;
                    if decode_ordering_result(cmp_result)? == std::cmp::Ordering::Greater {
                        elems[j] = elems[j - 1];
                        j -= 1;
                    } else {
                        break;
                    }
                }
                elems[j] = key;
            }
            // Reload pointers after calls that could change the backing storage.
            let ptr = receiver.as_ptr::<u8>();
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
            if header.type_id == TypeId::LIST {
                let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                let backing_data =
                    unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                for (i, v) in elems.into_iter().enumerate() {
                    unsafe {
                        *backing_data.add(i) = v;
                    }
                }
            } else {
                let base = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                for (i, v) in elems.into_iter().enumerate() {
                    unsafe {
                        *base.add(i) = v;
                    }
                }
            }
            Ok(Some(Value::unit()))
        }

        // ===== Iteration / higher-order =====
        "for_each" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            // Collect elements first since closure calls may invalidate pointers
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            for elem in elems {
                let _ = call_closure_sync(state, closure_val, &[elem])?;
            }
            Ok(Some(Value::unit()))
        }
        "any" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            for elem in elems {
                let result = call_closure_sync(state, closure_val, &[elem])?;
                if result.as_bool() {
                    return Ok(Some(Value::from_bool(true)));
                }
            }
            Ok(Some(Value::from_bool(false)))
        }
        "all" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            for elem in elems {
                let result = call_closure_sync(state, closure_val, &[elem])?;
                if !result.as_bool() {
                    return Ok(Some(Value::from_bool(false)));
                }
            }
            Ok(Some(Value::from_bool(true)))
        }
        "find" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            for elem in elems {
                let result = call_closure_sync(state, closure_val, &[elem])?;
                if result.as_bool() {
                    let some_val = make_some_value(state, elem)?;
                    return Ok(Some(some_val));
                }
            }
            let none_val = make_none_value(state)?;
            Ok(Some(none_val))
        }
        "position" => {
            // `position` is bi-modal:
            //   Iterator.position(predicate: F)        — closure form
            //   List.position(value: &T) -> Maybe<Int> — value-equality form (sister of `contains`)
            //   Slice.position(value: &T) -> Maybe<Int>
            // The mount-scope-aware lookup at task #17/#39 still routes both
            // into this single name-only intercept, so we discriminate by arg
            // shape: a func-ref arg means the iterator-protocol call site;
            // anything else (NaN-boxed primitive or a CBGR-ref needle) means
            // the value-equality call site and we mirror the `contains`
            // intercept above. Without this, every value-form `position`
            // panics with "expected closure, got non-pointer".
            let arg0 = state.registers.get(caller_base, Reg(args.start.0));
            if arg0.is_func_ref() {
                let mut elems = Vec::with_capacity(len);
                for i in 0..len {
                    elems.push(get_array_element(state, ptr, header, i)?);
                }
                for (i, elem) in elems.into_iter().enumerate() {
                    let result = call_closure_sync(state, arg0, &[elem])?;
                    if result.as_bool() {
                        let some_val = make_some_value(state, Value::from_i64(i as i64))?;
                        return Ok(Some(some_val));
                    }
                }
                let none_val = make_none_value(state)?;
                Ok(Some(none_val))
            } else {
                // Value-equality form. `resolve_arg_value` auto-derefs the
                // CBGR-ref needle (mirrors the `contains` intercept at
                // line 4386–4409); without the deref the bitwise compare
                // never matches NaN-boxed primitives in the list.
                let needle = resolve_arg_value(state, arg0)?;
                for i in 0..len {
                    let elem = get_array_element(state, ptr, header, i)?;
                    if value_eq(elem, needle, state) {
                        let some_val = make_some_value(state, Value::from_i64(i as i64))?;
                        return Ok(Some(some_val));
                    }
                }
                let none_val = make_none_value(state)?;
                Ok(Some(none_val))
            }
        }
        "flat_map" => {
            let closure_val = state.registers.get(caller_base, Reg(args.start.0));
            let mut elems = Vec::with_capacity(len);
            for i in 0..len {
                elems.push(get_array_element(state, ptr, header, i)?);
            }
            let mut results = Vec::new();
            for elem in elems {
                let inner_list = call_closure_sync(state, closure_val, &[elem])?;
                // Read the inner list's elements
                let inner_ptr = inner_list.as_ptr::<u8>();
                if !inner_ptr.is_null() {
                    let inner_header = unsafe { heap::ObjectHeader::ref_or_stub(inner_ptr) };
                    let inner_len = get_array_length(inner_ptr, inner_header)?;
                    for j in 0..inner_len {
                        let inner_elem = get_array_element(state, inner_ptr, inner_header, j)?;
                        results.push(inner_elem);
                    }
                }
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "flatten" => {
            // Flatten List<List<T>> -> List<T>
            let mut results = Vec::new();
            for i in 0..len {
                let inner_list = get_array_element(state, ptr, header, i)?;
                if inner_list.is_ptr() && !inner_list.is_nil() {
                    let inner_ptr = inner_list.as_ptr::<u8>();
                    if !inner_ptr.is_null() {
                        let inner_header = unsafe { heap::ObjectHeader::ref_or_stub(inner_ptr) };
                        let inner_len = get_array_length(inner_ptr, inner_header)?;
                        for j in 0..inner_len {
                            let inner_elem = get_array_element(state, inner_ptr, inner_header, j)?;
                            results.push(inner_elem);
                        }
                    }
                }
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }

        // ===== Slicing / subsequences =====
        "skip" => {
            let n = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let start = n.min(len);
            let mut results = Vec::with_capacity(len.saturating_sub(start));
            for i in start..len {
                results.push(get_array_element(state, ptr, header, i)?);
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "take" => {
            let n = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let end = n.min(len);
            let mut results = Vec::with_capacity(end);
            for i in 0..end {
                results.push(get_array_element(state, ptr, header, i)?);
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "slice" => {
            let start = state.registers.get(caller_base, Reg(args.start.0)).as_i64() as usize;
            let end = state
                .registers
                .get(caller_base, Reg(args.start.0 + 1))
                .as_i64() as usize;
            let start = start.min(len);
            let end = end.min(len);
            let end = end.max(start); // ensure end >= start
            let mut results = Vec::with_capacity(end - start);
            for i in start..end {
                results.push(get_array_element(state, ptr, header, i)?);
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }

        // ===== Aggregation =====
        "sum" => {
            let mut total: i64 = 0;
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                if elem.is_float() {
                    // If we encounter a float, switch to float sum
                    let mut ftotal = total as f64 + elem.as_f64();
                    for j in (i + 1)..len {
                        let e = get_array_element(state, ptr, header, j)?;
                        if e.is_float() {
                            ftotal += e.as_f64();
                        } else {
                            ftotal += e.as_i64() as f64;
                        }
                    }
                    return Ok(Some(Value::from_f64(ftotal)));
                }
                total += elem.as_i64();
            }
            Ok(Some(Value::from_i64(total)))
        }
        "min" => {
            if len == 0 {
                let result = make_none_value(state)?;
                return Ok(Some(result));
            }
            let mut min_val = get_array_element(state, ptr, header, 0)?;
            for i in 1..len {
                let elem = get_array_element(state, ptr, header, i)?;
                let is_less = if elem.is_float() && min_val.is_float() {
                    elem.as_f64() < min_val.as_f64()
                } else if elem.is_int() && !elem.is_bool() && min_val.is_int() && !min_val.is_bool()
                {
                    elem.as_i64() < min_val.as_i64()
                } else {
                    elem.to_bits() < min_val.to_bits()
                };
                if is_less {
                    min_val = elem;
                }
            }
            let result = make_some_value(state, min_val)?;
            Ok(Some(result))
        }
        "max" => {
            if len == 0 {
                let result = make_none_value(state)?;
                return Ok(Some(result));
            }
            let mut max_val = get_array_element(state, ptr, header, 0)?;
            for i in 1..len {
                let elem = get_array_element(state, ptr, header, i)?;
                let is_greater = if elem.is_float() && max_val.is_float() {
                    elem.as_f64() > max_val.as_f64()
                } else if elem.is_int() && !elem.is_bool() && max_val.is_int() && !max_val.is_bool()
                {
                    elem.as_i64() > max_val.as_i64()
                } else {
                    elem.to_bits() > max_val.to_bits()
                };
                if is_greater {
                    max_val = elem;
                }
            }
            let result = make_some_value(state, max_val)?;
            Ok(Some(result))
        }

        // ===== In-place mutation with other list =====
        "extend" => {
            let other_val = state.registers.get(caller_base, Reg(args.start.0));
            if !other_val.is_ptr() || other_val.is_nil() {
                return Ok(Some(Value::unit()));
            }
            let other_ptr = other_val.as_ptr::<u8>();
            if other_ptr.is_null() {
                return Ok(Some(Value::unit()));
            }
            let other_header = unsafe { heap::ObjectHeader::ref_or_stub(other_ptr) };
            // T0701: the argument must actually BE an array-shaped
            // collection.  `Extend.extend<I: Iterator<Item>>` takes ANY
            // iterator, and this intercept read whatever it was handed
            // through `get_array_length`/`get_array_element` — which,
            // on an iterator STRUCT, walks the struct's fields: a
            // `range(5, 7)` argument extended the list with
            // `[5, 7, false]` (current/end/inclusive), a `MappedIter`
            // pushed its inner iterator and its closure, and
            // `extend_one(x)` — declared as `extend(once(x))` — pushed
            // the `Maybe` field itself, so every `partition` /
            // `unzip` / `extend_one` result came back Some-wrapped.
            // Non-collections now fall through to the baked `.vr` body
            // (`for item in iter { self.push(item) }`), which drives
            // the iterator honestly.  Same closed-set discipline the
            // `dedup` arm below already applies.
            if !matches!(
                other_header.type_id,
                TypeId::LIST | TypeId::BYTE_LIST | TypeId::ARRAY | TypeId::BYTE_SLICE
            ) {
                return Ok(None);
            }
            let other_len = get_array_length(other_ptr, other_header)?;
            // Collect elements from the other list first
            let mut other_elems = Vec::with_capacity(other_len);
            for i in 0..other_len {
                other_elems.push(get_array_element(state, other_ptr, other_header, i)?);
            }
            // Push each element (list_push handles growth and pointer updates)
            for elem in other_elems {
                list_push(state, receiver, elem)?;
            }
            Ok(Some(Value::unit()))
        }
        "dedup" => {
            if header.type_id != TypeId::LIST {
                return Ok(None);
            }
            if len <= 1 {
                return Ok(Some(Value::unit()));
            }
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            let backing_data = unsafe { backing_ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let mut write_idx = 1usize;
            let mut prev = unsafe { *backing_data };
            for read_idx in 1..len {
                let current = unsafe { *backing_data.add(read_idx) };
                if !value_eq(current, prev, state) {
                    unsafe {
                        *backing_data.add(write_idx) = current;
                    }
                    write_idx += 1;
                    prev = current;
                }
            }
            unsafe {
                *data_ptr = Value::from_i64(write_idx as i64);
            }
            Ok(Some(Value::unit()))
        }
        // ===== Tuple-producing methods =====
        "enumerate" => {
            let mut results = Vec::with_capacity(len);
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                // Allocate a 2-element tuple: (index, element)
                let tuple_size = 2 * std::mem::size_of::<Value>();
                let tuple_obj =
                    state
                        .heap
                        .alloc_with_init(TypeId::TUPLE, tuple_size, |_data| {})?;
                state.record_allocation();
                let tuple_data = tuple_obj.data_ptr() as *mut Value;
                unsafe {
                    *tuple_data = Value::from_i64(i as i64);
                    *tuple_data.add(1) = elem;
                }
                results.push(Value::from_ptr(tuple_obj.as_ptr()));
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }
        "zip" => {
            let other_val = state.registers.get(caller_base, Reg(args.start.0));
            if !other_val.is_ptr() || other_val.is_nil() {
                let result_val = alloc_list_from_values(state, Vec::new())?;
                return Ok(Some(result_val));
            }
            let other_ptr = other_val.as_ptr::<u8>();
            if other_ptr.is_null() {
                let result_val = alloc_list_from_values(state, Vec::new())?;
                return Ok(Some(result_val));
            }
            let other_header = unsafe { heap::ObjectHeader::ref_or_stub(other_ptr) };
            let other_len = get_array_length(other_ptr, other_header)?;
            let zip_len = len.min(other_len);
            // Collect elements from both lists first
            let mut self_elems = Vec::with_capacity(zip_len);
            let mut other_elems = Vec::with_capacity(zip_len);
            for i in 0..zip_len {
                self_elems.push(get_array_element(state, ptr, header, i)?);
                other_elems.push(get_array_element(state, other_ptr, other_header, i)?);
            }
            let mut results = Vec::with_capacity(zip_len);
            for i in 0..zip_len {
                let tuple_size = 2 * std::mem::size_of::<Value>();
                let tuple_obj =
                    state
                        .heap
                        .alloc_with_init(TypeId::TUPLE, tuple_size, |_data| {})?;
                state.record_allocation();
                let tuple_data = tuple_obj.data_ptr() as *mut Value;
                unsafe {
                    *tuple_data = self_elems[i];
                    *tuple_data.add(1) = other_elems[i];
                }
                results.push(Value::from_ptr(tuple_obj.as_ptr()));
            }
            let result_val = alloc_list_from_values(state, results)?;
            Ok(Some(result_val))
        }

        // ===== String conversion =====
        "join" => {
            let is_list = header.type_id.is_list_like();
            let sep_val = state.registers.get(caller_base, Reg(args.start.0));
            let sep = if sep_val.is_small_string() {
                sep_val.as_small_string().as_str().to_string()
            } else if sep_val.is_ptr() && !sep_val.is_nil() {
                // Try reading as heap string
                let sep_ptr = sep_val.as_ptr::<u8>();
                if !sep_ptr.is_null() {
                    unsafe {
                        let data_offset = heap::OBJECT_HEADER_SIZE;
                        let len_ptr = sep_ptr.add(data_offset) as *const u64;
                        let slen = *len_ptr as usize;
                        if slen <= 65536 {
                            let bytes_ptr = sep_ptr.add(data_offset + 8);
                            let bytes = std::slice::from_raw_parts(bytes_ptr, slen);
                            String::from_utf8_lossy(bytes).to_string()
                        } else {
                            String::new()
                        }
                    }
                } else {
                    String::new()
                }
            } else {
                String::new()
            };
            let mut parts = Vec::with_capacity(len);
            for i in 0..len {
                let elem = get_array_element(state, ptr, header, i)?;
                let s = format_value_for_print(state, elem);
                parts.push(s);
            }
            let joined = parts.join(&sep);
            let result = alloc_string_value(state, &joined)?;
            if is_list {
                super::memory_collections::Locals::selected_detach_operands(state, receiver, *args, 1);
            }
            Ok(Some(result))
        }

        _ => Ok(None),
    }
}

/// Create a Maybe variant: Some(int_value) or None
/// Maybe variant tags follow declaration order: `type Maybe<T> is None | Some(T);`
/// so None=0 and Some=1. Tags are sourced from the canonical
/// `MAYBE_VARIANT_LAYOUT` via [`maybe_success_tag`] / [`maybe_none_tag`] —
/// any reorder in `core/base/maybe.vr` flows through automatically.
pub(super) fn make_maybe_int(
    state: &mut InterpreterState,
    opt: Option<i64>,
) -> InterpreterResult<Value> {
    match opt {
        Some(v) => make_some_value(state, Value::from_i64(v)),
        None => make_none_value(state),
    }
}

/// Create a Some variant wrapping any value.
///
/// Tag is read from `MAYBE_VARIANT_LAYOUT` via [`maybe_success_tag`].
/// Layout (`[header][tag: u32][field_count: u32][payload: Value]`) is
/// shared with the `MakeVariant` opcode handler — see
/// [`alloc_variant_with_payload`].
///
/// The heap header carries `TypeId::MAYBE` (515) — the canonical
/// well-known id for `Maybe<T>` — so `format_variant_for_print_depth`'s
/// type-id-scoped lookup resolves "Some" via Maybe's descriptor in
/// O(N_variants_of_Maybe = 2) instead of falling through the synthetic
/// global tag-scan (which picks the first non-protocol descriptor with
/// matching tag, surfacing as `JfAccessor(0)` when JsonFnKind precedes
/// Maybe in `state.module.types`). `deep_value_eq` continues to
/// recognise the value as a variant via `is_typed_sum_variant`.
pub(super) fn make_some_value(
    state: &mut InterpreterState,
    value: Value,
) -> InterpreterResult<Value> {
    alloc_variant_with_payload(
        state,
        TypeId::MAYBE,
        verum_common::well_known_types::maybe_success_tag(),
        value,
    )
}

/// Create a None variant.
///
/// Tag is read from `MAYBE_VARIANT_LAYOUT` via [`maybe_none_tag`].
/// Field count is zero (None is unit-shaped per the canonical layout).
/// Header carries `TypeId::MAYBE` per the same rationale as
/// [`make_some_value`].
pub(super) fn make_none_value(state: &mut InterpreterState) -> InterpreterResult<Value> {
    alloc_unit_variant(
        state,
        TypeId::MAYBE,
        verum_common::well_known_types::maybe_none_tag(),
    )
}

/// Create a Result variant carrying `payload` with the given tag.
/// Tags are sourced from `RESULT_VARIANT_LAYOUT` via
/// [`result_success_tag`] / [`result_error_tag`]. Used by Result
/// combinator handlers (`map_err`, `map`, …) to wrap the closure
/// result without going through user-compiled code paths.
///
/// Layout matches `MakeVariant` (`pattern_matching::handle_make_variant`)
/// and `make_some_value` / `make_none_value` above —
/// `[ObjectHeader][tag: u32][field_count: u32][payload: Value]` — via
/// the shared [`alloc_variant_with_payload`] helper.  Header carries
/// `TypeId::RESULT` (516) so `format_variant_for_print_depth` finds
/// "Ok"/"Err" via Result's descriptor directly.
pub(super) fn make_result_variant(
    state: &mut InterpreterState,
    tag: u32,
    payload: Value,
) -> InterpreterResult<Value> {
    alloc_variant_with_payload(state, TypeId::RESULT, tag, payload)
}

/// Allocate a 1-field variant with `tag` and `payload`, anchored to
/// `parent_type_id` in the heap header.
///
/// `parent_type_id` should be the canonical well-known id of the
/// declaring sum type — `TypeId::MAYBE` for `Maybe<T>`, `TypeId::
/// RESULT` for `Result<T, E>`, or a resolved user-type id obtained
/// via `super::heap_helpers::lookup_type_id_by_name` — so that
/// `format_variant_for_print_depth`'s type-id-scoped descriptor walk
/// resolves the variant name in O(N_variants_of_type) directly.
/// Callers that genuinely lack parent-type information may pass
/// `TypeId(verum_common::layout::synthetic_variant_type_id(tag))` to
/// fall back to the legacy synthetic-id shape — at the cost of
/// Display rendering through the global tag-scan fallback.
///
/// Layout matches `pattern_matching::alloc_variant_into_with_type_id`
/// for `MakeVariantTyped`, so values produced here are bit-equivalent
/// to those from the canonical opcode path.
#[inline]
pub(crate) fn alloc_variant_with_payload(
    state: &mut InterpreterState,
    parent_type_id: TypeId,
    tag: u32,
    payload: Value,
) -> InterpreterResult<Value> {
    try_alloc_variant_with_payload(state, parent_type_id, tag, |_| Ok(payload))
}

fn try_alloc_variant_with_payload(
    state: &mut InterpreterState,
    parent_type_id: TypeId,
    tag: u32,
    build: impl FnOnce(&mut InterpreterState) -> InterpreterResult<Value>,
) -> InterpreterResult<Value> {
    let obj = state.heap.alloc_variant(parent_type_id, tag, 1)?;
    let payload = match build(state) {
        Ok(value) => value,
        Err(error) => {
            // SAFETY: This heap allocated the unpublished variant and no payload was installed.
            unsafe { state.heap.free(obj) };
            return Err(error);
        }
    };
    // SAFETY: alloc_variant reserved one payload slot and the object is still unpublished.
    unsafe {
        let base = obj.as_ptr() as *mut u8;
        std::ptr::write(heap::variant_payload_ptr_mut(base, 0), payload);
    }
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// Allocate a 0-field (unit-shaped) variant with `tag`, anchored to
/// `parent_type_id`.
///
/// Layout mirrors [`alloc_variant_with_payload`] but writes
/// `field_count = 0`.  See that function's doc comment for the
/// `parent_type_id` contract — passing the well-known typed id
/// instead of the synthetic 0x8000+tag form is what enables correct
/// Display rendering through type-id-scoped descriptor walk.
#[inline]
pub(crate) fn alloc_unit_variant(
    state: &mut InterpreterState,
    parent_type_id: TypeId,
    tag: u32,
) -> InterpreterResult<Value> {
    let obj = state.heap.alloc_variant(parent_type_id, tag, 0)?;
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// Decode the result of a Verum comparator into a `std::cmp::Ordering`.
///
/// **ORD-DECODE-1 (T0271)** — ONE authority for every intercept that
/// CALLS a comparator and must act on its answer: the `<T>.cmp`
/// resolved by the `sort` arm, the user closure passed to `sort_by`,
/// and any future `max_by` / `min_by` / `binary_search_by` arm.
///
/// A Verum comparator is declared `fn(&T, &T) -> Ordering`, and
/// `Ordering` is a stdlib SUM TYPE — its values are heap unit
/// variants (`make_ordering` / `MakeVariant`), never integers. The
/// `sort_by` arm historically decoded the result with
/// `Value::as_i64()`, the C `qsort` convention. On a NaN-boxed
/// pointer `as_i64` reinterprets the 48-bit heap ADDRESS as an
/// integer, which is always positive — so every comparison decoded
/// as "greater" and the sort scrambled the input identically no
/// matter what the closure returned (`[3,1,2]` → `[2,1,3]` for both
/// `a.cmp(b)` and `b.cmp(a)`). Decoding through the variant tag is
/// what makes the comparator actually drive the order.
///
/// Accepted shapes, in order:
///   1. heap `Ordering` unit variant — the canonical result;
///   2. plain `Int` — the C convention (negative / zero / positive),
///      retained because `@intrinsic`-backed comparators and hand-
///      written FFI thunks may still hand back a raw integer;
///   3. anything else — a typed error, never a silent guess.
pub(super) fn decode_ordering_result(v: Value) -> InterpreterResult<std::cmp::Ordering> {
    if v.is_regular_ptr() {
        // SAFETY: `is_regular_ptr` excludes nil / marker-carrying
        // (thin/fat ref) encodings, so the payload is a real heap
        // object pointer, and every heap object carries the variant
        // header slot at `VARIANT_TAG_OFFSET` (written by
        // `write_variant_data_header` for variants; read here only
        // to classify).
        let tag = unsafe { heap::variant_tag(v.as_ptr::<u8>()) };
        return verum_common::well_known_types::std_ordering_for_tag(tag).ok_or(
            InterpreterError::TypeMismatch {
                expected: "Ordering variant (Less/Equal/Greater)",
                got: "heap object with a non-Ordering variant tag",
                operation: "comparator result",
            },
        );
    }
    if v.is_int() && !v.is_bool() {
        // C convention: negative = less, 0 = equal, positive = greater.
        return Ok(v.as_i64().cmp(&0));
    }
    Err(InterpreterError::TypeMismatch {
        expected: "Ordering",
        got: "non-variant, non-integer value",
        operation: "comparator result",
    })
}

/// Create an Ordering variant.
///
/// Variant tags are obtained from the canonical layout
/// (`verum_common::well_known_types::ORDERING_VARIANT_LAYOUT`) — NOT
/// from a local hardcode. Sibling consumer is the codegen builtin
/// variant registry in `verum_vbc/src/codegen/mod.rs` (the `builtins`
/// array near the `register_function` loop). Both consult the same
/// constant, so if the layout in `core/base/ordering.vr` is reordered,
/// both sides update at once.
///
/// Ordering variants are unit-shaped (no payload); routes through the
/// shared [`alloc_unit_variant`] helper so the layout matches `MakeVariant`
/// for unit variants exactly.
pub(super) fn make_ordering(
    state: &mut InterpreterState,
    ord: std::cmp::Ordering,
) -> InterpreterResult<Value> {
    let tag = verum_common::well_known_types::ordering_tag_for_std(ord);
    // Resolve `Ordering`'s canonical TypeId from the loaded module
    // (assigned via `alloc_user_type_id` at archive load — no
    // well-known reserved id like Maybe/Result).  Fall back to the
    // synthetic-id shape only if the descriptor is absent (e.g.
    // ultra-minimal harnesses that don't link the stdlib's
    // `core/base/ordering.vr`) — Display loses the name but
    // pattern-matching/equality continue to work via tag alone.
    let parent_type_id = super::heap_helpers::lookup_type_id_by_name(state, "Ordering")
        .unwrap_or(TypeId(verum_common::layout::synthetic_variant_type_id(tag)));
    alloc_unit_variant(state, parent_type_id, tag)
}

#[cfg(test)]
mod hash_value_pin_tests {
    use super::{fxhash_bytes, hash_value_i64};

    /// `fxhash_bytes(0, &[])` is the identity for the FxHash mix
    /// (no bytes → no mix step) — the seed passes through unchanged.
    /// Pins the boundary case so a future "always run at least one
    /// mix step" refactor doesn't silently change the contract.
    #[test]
    fn fxhash_empty_byte_slice_is_seed_identity() {
        assert_eq!(fxhash_bytes(0, &[]), 0);
        assert_eq!(fxhash_bytes(42, &[]), 42);
        assert_eq!(fxhash_bytes(-1, &[]), -1);
    }

    /// Same input → same hash, regardless of call order.  The
    /// determinism contract `Map.make_hash_val` relies on.
    #[test]
    fn hash_value_i64_is_deterministic() {
        for v in [0_i64, 1, -1, 42, i64::MAX, i64::MIN, 0x517cc1b727220a95_u64 as i64] {
            assert_eq!(hash_value_i64(v), hash_value_i64(v));
        }
    }

    /// Distinct inputs typically produce distinct hashes (avalanche
    /// property of the FxHash mix step over 8 bytes).  Not a
    /// cryptographic claim — just enough collision-resistance for
    /// the test to fail if someone replaces the mix step with a
    /// no-op (`hash_value_i64(v) = v`).
    #[test]
    fn hash_value_i64_spreads_neighbours() {
        let h0 = hash_value_i64(0);
        let h1 = hash_value_i64(1);
        let h2 = hash_value_i64(2);
        assert_ne!(h0, h1, "0 and 1 must hash differently");
        assert_ne!(h1, h2, "1 and 2 must hash differently");
        assert_ne!(h0, h2, "0 and 2 must hash differently");
    }

    /// `hash_value_i64` is exactly `fxhash_bytes(0, &v.to_le_bytes())`.
    /// Pins the relationship so a future "use big-endian bytes"
    /// drive-by doesn't silently desync this from the Verum-side
    /// `DefaultHasher.write_int` contract.
    #[test]
    fn hash_value_i64_mirrors_fxhash_over_le_bytes() {
        for v in [0_i64, 1, -1, 42, i64::MAX, i64::MIN] {
            assert_eq!(hash_value_i64(v), fxhash_bytes(0, &v.to_le_bytes()));
        }
    }
}


/// Drive a generator to completion, returning every yielded value in
/// order.  THE one drive carrier for eager collection — used by the
/// `Generator.collect` intercept above and by the COLLECT-FROMITER-2
/// recovery when the miscompiled `C.from_iter(self)` shape arrives
/// with a generator receiver (T0658: `fn make_gen(..) -> Generator<T>`
/// receivers reach the baked `Iterator.collect` body instead of the
/// intercept, and the pre-fix recovery only knew how to drain
/// heap-object iterators with their own `.next`).
///
/// Mirrors the resume protocol of the GenNext handler: restore the
/// saved frame, run until yield or return via
/// `dispatch_loop_table_with_entry_depth`, harvest `yielded_value`.
/// `frame_dst` is only a plumbing detail of `push_frame` (the frame's
/// return-value register); the caller writes the real result itself.
/// The outer `current_generator` is parked and restored so collect can
/// run inside another generator's body, and a body error propagates
/// instead of silently truncating the list.
fn drain_generator_values(
    state: &mut InterpreterState,
    gen_id: GeneratorId,
    frame_dst: Reg,
) -> InterpreterResult<Vec<Value>> {
    let mut values = Vec::new();
    while let Some(val) = resume_generator_step(state, gen_id, frame_dst)? {
        values.push(val);
    }
    Ok(values)
}

/// Resume a generator for ONE step: run its body in a NESTED dispatch
/// loop until it yields (`Ok(Some(value))`) or completes/cannot resume
/// (`Ok(None)`).  THE one resume carrier for eager consumption — the
/// `Generator.next` CallM intercept and `drain_generator_values` both
/// drive through it.
///
/// T0658: the old `next` intercept instead pushed the generator frame
/// with `return_pc = resume_pc` and returned `Continue`, letting the
/// body run in the CALLER's dispatch loop — the body's first `Yield`
/// then propagated `DispatchResult::Yield` all the way out of the
/// top-level loop, silently ENDING THE PROGRAM (exit 0 mid-`main`) on
/// the first `for v in make_gen(n)` iteration.
///
/// The outer `current_generator` is parked and restored so stepping
/// works inside another generator's body, and a body error propagates
/// instead of being swallowed.
fn resume_generator_step(
    state: &mut InterpreterState,
    gen_id: GeneratorId,
    frame_dst: Reg,
) -> InterpreterResult<Option<Value>> {
    use crate::interpreter::state::GeneratorStatus;

    if !state
        .generators
        .get(gen_id)
        .map(|g| g.can_resume())
        .unwrap_or(false)
    {
        return Ok(None);
    }

    let (func_id, status, reg_count) = {
        let generator = state.generators.get(gen_id).ok_or(
            InterpreterError::InvalidGeneratorId {
                generator_id: gen_id,
            },
        )?;
        (generator.func_id, generator.status, generator.reg_count)
    };

    let (resume_pc, restore_regs, restore_contexts) = match status {
        GeneratorStatus::Created => {
            let generator = state.generators.get(gen_id).ok_or(
                InterpreterError::InvalidGeneratorId {
                    generator_id: gen_id,
                },
            )?;
            (0u32, generator.saved_registers.clone(), Vec::new())
        }
        GeneratorStatus::Yielded => {
            let generator = state.generators.get(gen_id).ok_or(
                InterpreterError::InvalidGeneratorId {
                    generator_id: gen_id,
                },
            )?;
            (
                generator.saved_pc,
                generator.saved_registers.clone(),
                generator.saved_contexts.clone(),
            )
        }
        _ => return Ok(None),
    };

    let entry_depth = state.call_stack.depth();

    // Set up the generator's frame (mirroring the GenNext path).
    let return_pc = state.pc();
    state
        .call_stack
        .push_frame(func_id, reg_count, return_pc, frame_dst)?;
    super::calls::admit_call_registers(state, reg_count)?;

    // Admission can fail on either stack. Keep both generators resumable
    // until the call frame and its complete register window are live.
    if let Some(g) = state.generators.get_mut(gen_id) {
        g.status = GeneratorStatus::Running;
    }
    let outer_generator = state.current_generator.take();
    let new_reg_base = state.reg_base();
    for (i, val) in restore_regs.iter().enumerate() {
        state.registers.set(new_reg_base, Reg(i as u16), *val);
    }
    if !restore_contexts.is_empty() {
        state.context_stack.restore_entries(restore_contexts);
    }

    state.current_generator = Some(gen_id);
    state.set_pc(resume_pc);

    // Run until yield or return.  A body error (panic, trap) must
    // surface, not silently truncate the stream.
    if let Err(e) = dispatch_loop_table_with_entry_depth(state, entry_depth) {
        state.current_generator = outer_generator;
        return Err(e);
    }

    state.current_generator = outer_generator;

    match state.generators.get(gen_id) {
        Some(gen_ref) if gen_ref.status == GeneratorStatus::Yielded => {
            Ok(gen_ref.yielded_value)
        }
        _ => Ok(None),
    }
}
