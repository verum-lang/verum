//! Text extended opcode handler for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
use crate::value::Value;

/// TextExtended (0x79) - Text parsing and conversion operations.
///
/// Format: `[0x79] [sub_opcode:u8] [operands...]`
///
/// Sub-opcodes:
/// - 0x00: Copy - Copy a borrowed Text value
/// - 0x10: ParseInt - Parse integer from Text
/// - 0x11: ParseFloat - Parse float from Text
/// - 0x20: IntToText - Convert integer to Text
/// - 0x21: FloatToText - Convert float to Text
/// - 0x30: ByteLen - Get Text length in bytes
/// - 0x31: CharLen - Get Text length in characters
/// - 0x32: IsEmpty - Check if Text is empty
/// - 0x33: IsUtf8 - Check if Text is valid UTF-8
/// - 0x37: AppendReserved - Copy a borrowed Text into reserved storage
///
/// Performance: ~2ns dispatch via Rust match (vs ~15ns for LibraryCall)
pub(in super::super) fn handle_text_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // A successful commit consumes complete validated envelopes. Never
    // reposition the PC from inside the ordinary envelope body.
    if let Some(frame) = state.call_stack.current() {
        let (function, at) = (frame.function, frame.pc as usize);
        use super::memory_collections::Locals;
        use crate::instruction::TextSubOpcode;
        let sub = state.cached_function_bytecode(function).and_then(|code| code.get(at)).copied();
        if sub == Some(TextSubOpcode::AsBytes as u8) && Locals::execute_views(state)
            || sub == Some(TextSubOpcode::Trim as u8) && Locals::execute_trim(state)? {
            return Ok(DispatchResult::Continue);
        }
    }
    dispatch_enveloped(state, text_extended_body)
}

/// An indexed region may cache just the operands of its last instruction.
/// They refer to the immutable admitted image. Each visit still resolves
/// the actual source and mode after all preceding writes and retirements.
#[derive(Clone, Copy)]
pub(super) struct IndexedTrim([crate::instruction::Reg; 3]);

impl IndexedTrim {
    pub(super) fn decode(bytes: &[u8], slots: u16) -> verum_common::Maybe<Self> {
        let regs = crate::encoding::decode_text_ternary(bytes, "Text affix/trim").ok()?;
        regs.iter().all(|r| r.0 < slots).then_some(Self(regs))
    }

    /// Called with Trim already charged and PC at the sub-op. The bounded
    /// loan may resume beyond this envelope. Ordinary execution on a miss
    /// retains the envelope's exact error PC and the original allocation.
    pub(super) fn execute(
        self,
        state: &mut InterpreterState,
        end: u32,
    ) -> InterpreterResult<DispatchResult> {
        if super::memory_collections::Locals::execute_trim(state)? {
            return Ok(DispatchResult::Continue);
        }
        super::envelope::with_envelope(state, |state, sub| {
            debug_assert_eq!(sub, crate::instruction::TextSubOpcode::Trim as u8);
            // Match read_operand's cursor during allocation and errors.
            state.set_pc(end);
            self.apply(state)
        })
    }

    fn apply(self, state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
        let [dst, text, mode] = self.0;
        let value = super::text_storage::trim_checked(
            state,
            state.get_reg(text),
            state.get_reg(mode),
        )?;
        state.set_reg(dst, value);
        Ok(DispatchResult::Continue)
    }
}

/// Resolve the current receiver even if earlier operations in a
/// decoded region replaced the original allocation.
#[inline]
pub(super) fn write_extent(
    state: &mut InterpreterState,
    query: crate::instruction::TextSubOpcode,
    dst: crate::instruction::Reg,
    src: crate::instruction::Reg,
) -> InterpreterResult<()> {
    use crate::instruction::TextSubOpcode;
    let (len, capacity) = super::text_storage::extents(state, state.get_reg(src))?;
    let result = match query {
        TextSubOpcode::IsEmpty => Value::from_bool(len == 0),
        TextSubOpcode::Capacity => Value::from_i64(capacity as i64),
        _ => Value::from_i64(len as i64),
    };
    state.set_reg(dst, result);
    Ok(())
}

/// `TextExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition — an arm may
/// read any number of operands, and may `return` early, without desynchronising
/// the instruction stream.
fn text_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    use crate::instruction::TextSubOpcode;

    let sub_op = TextSubOpcode::from_byte(sub_op_byte);
    if sub_op == Some(TextSubOpcode::AppendReserved) {
        let pc = state.pc() as usize;
        let [dst, destination, source] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_append(&bytes[*cursor..])?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_APPEND_RESERVED_VERSION
            || !function.is_some_and(|f| [dst, destination, source].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc, message: "reserved Text append requires VBC 2.159 and three in-frame registers".into(),
            });
        }
        super::text_storage::append_reserved(state, state.get_reg(destination), state.get_reg(source))?;
        state.set_reg(dst, Value::unit());
        return Ok(DispatchResult::Continue);
    }
    if sub_op == Some(TextSubOpcode::Slice) {
        let pc = state.pc() as usize;
        let [dst, text, start, end] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_slice(&bytes[*cursor..])?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION
            || !function.is_some_and(|f| [dst, text, start, end].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc, message: "checked Text slice requires VBC 2.163 and four in-frame registers".into(),
            });
        }
        let value = super::text_storage::slice_checked(
            state,
            state.get_reg(text),
            state.get_reg(start),
            state.get_reg(end),
        )?;
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    }
    if matches!(
        sub_op,
        Some(TextSubOpcode::HasPrefix | TextSubOpcode::HasSuffix | TextSubOpcode::Trim)
    ) {
        let pc = state.pc() as usize;
        let [dst, text, operand] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_ternary(&bytes[*cursor..], "Text affix/trim")?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_SLICE_OPS_VERSION
            || !function.is_some_and(|f| [dst, text, operand].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc, message: "checked Text affix/trim requires VBC 2.163 and three in-frame registers".into(),
            });
        }
        let result = match sub_op {
            Some(TextSubOpcode::HasPrefix) => {
                let matched = super::text_storage::has_prefix(
                    state,
                    state.get_reg(text),
                    state.get_reg(operand),
                )?;
                Value::from_bool(matched)
            }
            Some(TextSubOpcode::HasSuffix) => {
                let matched = super::text_storage::has_suffix(
                    state,
                    state.get_reg(text),
                    state.get_reg(operand),
                )?;
                Value::from_bool(matched)
            }
            Some(TextSubOpcode::Trim) => return IndexedTrim([dst, text, operand]).apply(state),
            _ => unreachable!(),
        };
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }
    if sub_op == Some(TextSubOpcode::Split) {
        let pc = state.pc() as usize;
        let [dst, text, sep] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_ternary(&bytes[*cursor..], "Text split")?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION
            || !function.is_some_and(|f| [dst, text, sep].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc, message: "checked Text split requires VBC 2.164 and three in-frame registers".into(),
            });
        }
        let list_val = super::text_storage::split_checked(
            state,
            state.get_reg(text),
            state.get_reg(sep),
        )?;
        state.set_reg(dst, list_val);
        let _ = super::memory_collections::Locals::published_split(state, dst, list_val);
        return Ok(DispatchResult::Continue);
    }
    if sub_op == Some(TextSubOpcode::FxHash) {
        let pc = state.pc() as usize;
        let [dst, text] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_binary(&bytes[*cursor..], "Text FxHash")?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_SPLIT_HASH_OPS_VERSION
            || !function.is_some_and(|f| [dst, text].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc, message: "checked Text FxHash requires VBC 2.164 and two in-frame registers".into(),
            });
        }
        let hash = super::text_storage::fxhash_checked(state, state.get_reg(text))?;
        state.set_reg(dst, Value::try_from_i64(hash)?);
        return Ok(DispatchResult::Continue);
    }
    if matches!(sub_op, Some(TextSubOpcode::Eq | TextSubOpcode::Cmp)) {
        let is_eq = sub_op == Some(TextSubOpcode::Eq);
        let label = if is_eq { "Text eq" } else { "Text cmp" };
        let pc = state.pc() as usize;
        let [dst, lhs, rhs] = read_operand(state, |bytes, cursor| {
            let regs = crate::encoding::decode_text_ternary(&bytes[*cursor..], label)?;
            *cursor = bytes.len();
            Ok(regs)
        })?;
        let function = state.call_stack.current().and_then(|frame| state.module.get_function(frame.function));
        if state.module.header.version_minor < crate::format::TEXT_EQ_CMP_OPS_VERSION
            || !function.is_some_and(|f| [dst, lhs, rhs].iter().all(|r| r.0 < f.register_count))
        {
            return Err(InterpreterError::InvalidBytecode {
                pc,
                message: format!("checked {label} requires VBC 2.165 and three in-frame registers"),
            });
        }
        let result = if is_eq {
            let matched = super::text_storage::eq_checked(
                state,
                state.get_reg(lhs),
                state.get_reg(rhs),
            )?;
            Value::from_bool(matched)
        } else {
            let ord = super::text_storage::cmp_checked(
                state,
                state.get_reg(lhs),
                state.get_reg(rhs),
            )?;
            Value::from_i64(ord)
        };
        state.set_reg(dst, result);
        return Ok(DispatchResult::Continue);
    }
    let dst = read_reg(state)?;

    match sub_op {
        Some(
            TextSubOpcode::AppendReserved
            | TextSubOpcode::Slice
            | TextSubOpcode::HasPrefix
            | TextSubOpcode::HasSuffix
            | TextSubOpcode::Trim
            | TextSubOpcode::Split
            | TextSubOpcode::FxHash
            | TextSubOpcode::Eq
            | TextSubOpcode::Cmp,
        ) => unreachable!("complete envelope consumed above"),
        Some(TextSubOpcode::AdoptOwned) => {
            let pointer = read_reg(state)?;
            let len = read_reg(state)?;
            let capacity = read_reg(state)?;
            let value = super::text_storage::adopt_owned(state,
                state.get_reg(pointer), state.get_reg(len), state.get_reg(capacity))?;
            state.set_reg(dst, value);
        }
        Some(TextSubOpcode::ReleaseStorage) => {
            let receiver = read_reg(state)?;
            let value = super::cbgr_helpers::resolve_receiver(state, state.get_reg(receiver))?;
            if !value.is_small_string() {
                super::text_storage::TextStorage::checked(state, value)?.release_contents(state)?;
            }
            state.set_reg(dst, Value::unit());
        }
        Some(TextSubOpcode::TryZeroOwned) => {
            let receiver = read_reg(state)?;
            let erased = super::text_storage::try_zero_owned(state, state.get_reg(receiver))?;
            state.set_reg(dst, Value::from_bool(erased));
        }
        Some(TextSubOpcode::Copy) => {
            let src = read_reg(state)?;
            let value = super::cbgr_helpers::resolve_receiver(state, state.get_reg(src))?;
            let text_val = super::copy_typed::copy_declared(
                state, value, &crate::types::TypeRef::Concrete(crate::types::TypeId::TEXT),
            )?;
            state.set_reg(dst, text_val);
        }
        // The parse / render / byte-len handlers below were small-string-only
        // STUBS until 2026-07-03: any heap/builder Text — and any `&Text`
        // argument, which is what the declared signatures take — fell into
        // the `else` branch and answered 0/nil; IntToText/FloatToText
        // TRUNCATED every result to 6 characters to fit the small-string
        // box; and the parsers returned a raw Int/Float where the stdlib
        // signatures promise `Maybe<…>`.  They now use the canonical
        // machinery: `string_helpers::extract_string` (CBGR-deref + all
        // three Text representations), `alloc_string_value` (small OR heap
        // result, no truncation), and the `make_maybe`/`make_some`/
        // `make_none` variant builders.
        Some(TextSubOpcode::ParseInt) => {
            let text_reg = read_reg(state)?;
            let text = state.get_reg(text_reg);
            let s = super::string_helpers::extract_string(&text, state);
            // Full-string parse: surrounding whitespace tolerated, any
            // other trailing garbage is None.
            let parsed = s.trim().parse::<i64>().ok();
            let result = super::method_dispatch::make_maybe_int(state, parsed)?;
            state.set_reg(dst, result);
        }
        Some(TextSubOpcode::ParseFloat) => {
            let text_reg = read_reg(state)?;
            let text = state.get_reg(text_reg);
            let s = super::string_helpers::extract_string(&text, state);
            let result = match s.trim().parse::<f64>() {
                Ok(f) => super::method_dispatch::make_some_value(state, Value::from_f64(f))?,
                Err(_) => super::method_dispatch::make_none_value(state)?,
            };
            state.set_reg(dst, result);
        }
        Some(op @ (TextSubOpcode::IntToText | TextSubOpcode::UIntToText)) => {
            let src = read_reg(state)?;
            let value = state.get_reg(src);
            let text = integer_text(state, value, op == TextSubOpcode::UIntToText)?;
            state.set_reg(dst, text);
        }
        Some(TextSubOpcode::FloatToText) => {
            let value_reg = read_reg(state)?;
            let value = state.get_reg(value_reg);
            // Float-ness is a fact the VALUE carries.  What selects this
            // opcode is `emit_value_to_text`'s static type — a HINT that can
            // name a different callee than the one that ran: `f"{min(3, 7)}"`
            // types the call from the stdlib `min(Float, Float) -> Float`
            // while the emitted callee returns the Int it was handed, so the
            // operand arrives as an integer NaN-box.  Reading those bits as
            // an f64 yields a quiet NaN — a WRONG ANSWER THAT LOOKS LIKE A
            // VALUE, which is worse than a refusal.  Ask the tag: only a
            // genuine float takes the float path (spelling unchanged, so no
            // call site that is correct today shifts), and everything else —
            // integers, refs, the NaN box — renders through the canonical
            // value formatter, the same authority `print` uses.
            let s = if value.is_float() {
                // Rust's shortest-round-trip rendering ("1.5", "-0.25") — the
                // canonical form text_parse_float accepts back verbatim.
                format!("{}", value.as_f64())
            } else {
                super::debug::format_value_for_print(state, value)
            };
            let text_val = super::string_helpers::alloc_string_value(state, &s)?;
            state.set_reg(dst, text_val);
        }
        Some(query @ (TextSubOpcode::ByteLen | TextSubOpcode::IsEmpty | TextSubOpcode::Capacity)) => {
            let src = read_reg(state)?;
            write_extent(state, query, dst, src)?;
        }
        Some(TextSubOpcode::CharLen) => {
            // Get Text length in characters — canonical extraction, same
            // small-string-only-stub history as ByteLen above.
            let text_reg = read_reg(state)?;
            let text = state.get_reg(text_reg);
            let s = super::string_helpers::extract_string(&text, state);
            state.set_reg(dst, Value::from_i64(s.chars().count() as i64));
        }
        Some(TextSubOpcode::IsUtf8) => {
            // Text type is always valid UTF-8
            let _text_reg = read_reg(state)?;
            state.set_reg(dst, Value::from_bool(true));
        }
        Some(TextSubOpcode::AsBytes) => {
            // Borrow a Text as a byte slice — a BYTE_SLICE (528) heap
            // object `[ObjectHeader][ptr: i64][len: i64]` (ARCH-P5) —
            // handling small-string, heap-string, and reference forms.
            //

            // The runtime representation of Text:
            //  small string → 6 bytes packed into the NaN-boxed Value itself
            //  heap string → pointer to the canonical TEXT record
            //  `[ObjectHeader]{ptr, len, cap}[bytes…]` (ARCH-P5 final leg)
            // Reading `self.ptr` via GetF is wrong for small strings, so we
            // materialise the byte view here. References (`&Text`) first
            // deref to reach the underlying Text value.
            let text_reg = read_reg(state)?;
            use super::super::super::heap;

            // A tracked &list[i] names a Value slot, whereas a borrow of
            // an object may already name the Text header. Never peel the
            // latter as a slot, or inspect an unregistered address as a
            // header. Validate forwarded register borrows at every hop.
            let mut text = super::cbgr_helpers::require_register_value(state, state.get_reg(text_reg))?;
            if text.is_thin_ref()
                || text.is_projected_slot()
                || (text.is_regular_ptr()
                    && state.cbgr_mutable_ptrs.contains(&text.as_ptr::<u8>().addr())
                    && !state.heap.contains(text.as_ptr()))
            {
                text = super::cbgr_helpers::read_live_reference(state, text)?;
            }

            // A normal successor always sees a freshly written BYTE_SLICE.
            // In particular, an invalid address must trap before publication,
            // never let an old value in dst masquerade as a view.
            // Inline Text has no address that can outlive its register.
            // Give the descriptor its bytes in the same stable allocation
            // as a byte literal. Empty views keep the canonical sentinel.
            let obj = if text.is_small_string() {
                let inline = text.as_small_string();
                if inline.as_bytes().is_empty() {
                    state.heap.alloc_byte_slice(std::ptr::null_mut(), 0)?
                } else {
                    state.heap.alloc_byte_literal(inline.as_bytes())?
                }
            } else {
                let (ptr, len) = if text.is_fat_ref() {
                    // A raw slice from slice_from_raw_parts.
                    let fr = text.as_fat_ref();
                    (fr.ptr(), fr.len())
                } else if text.is_regular_ptr()
                    && state.heap.contains(text.as_ptr())
                    && let Some(view) = heap::value_as_byte_slice(&text)
                {
                    view
                } else {
                    let storage = super::text_storage::TextStorage::checked(state, text)?;
                    (storage.data.cast_mut(), storage.len as u64)
                };
                state.heap.alloc_byte_slice(ptr, len)?
            };
            state.record_allocation();
            state.set_reg(dst, Value::from_ptr(obj.as_ptr() as *mut u8));
            super::memory_collections::Locals::track_view(state, dst, &obj);
        }
        None => {
            return Err(InterpreterError::InvalidBytecode {
                pc: state.pc() as usize,
                message: format!("Unknown TextExtended sub-opcode: 0x{:02X}", sub_op_byte),
            });
        }
    }

    Ok(DispatchResult::Continue)
}

/// Render with Rust's integer Display directly into bounded scratch. Decimal
/// u128 needs at most 39 digits, and i128::MIN also needs the sign. Only
/// the canonical guest Text can outlive this instruction. T0272 and T0364
/// select width from the actual box, signedness from the issued opcode.
fn integer_text(
    state: &mut InterpreterState,
    value: Value,
    unsigned: bool,
) -> InterpreterResult<Value> {
    use std::io::Write;

    const WIDTH: usize = 40;
    let mut bytes = [0u8; WIDTH];
    let mut rest = bytes.as_mut_slice();
    match (value.is_boxed_i128(), unsigned) {
        (false, false) => write!(rest, "{}", value.as_i64()),
        (false, true) => write!(rest, "{}", value.as_i64() as u64),
        (true, false) => write!(rest, "{}", value.as_i128_raw() as i128),
        (true, true) => write!(rest, "{}", value.as_i128_raw()),
    }
    .map_err(|_| InterpreterError::InvalidOperand {
        message: "decimal integer exceeds its representation bound".into(),
    })?;
    let written = WIDTH - rest.len();
    super::string_helpers::alloc_text_bytes_value(state, &bytes[..written])
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/integer_text.rs"]
mod integer_text_tests;
