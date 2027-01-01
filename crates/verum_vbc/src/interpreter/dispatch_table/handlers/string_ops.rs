//! String operation handlers for VBC interpreter.

use super::super::super::error::InterpreterResult;
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::format_value_for_print;
use super::bytecode_io::*;
use crate::value::Value;

// ============================================================================
// String Operations
// ============================================================================

/// ToString (0x7A) - Convert value to string.
///
/// Encoding: opcode + dst + src
/// Effect: Converts `src` value to a string representation and stores in `dst`.
pub(in super::super) fn handle_to_string(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let value = state.get_reg(src);

    let result = super::text_storage::display_value(state, value)?;
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

/// Concat (0x7B) - Concatenate strings.
///
/// Encoding: opcode + dst + a + b
/// Effect: Concatenates strings `a` and `b` into `dst`.
pub(in super::super) fn handle_concat(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a_reg = read_reg(state)?;
    let b_reg = read_reg(state)?;

    let a_value = state.get_reg(a_reg);
    let b_value = state.get_reg(b_reg);

    let result = concat_values(state, a_value, b_value)?;
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}

/// Concat and the text arms of erased addition share one ownership
/// boundary. Validate both direct operands before any display fallback.
pub(super) fn concat_values(
    state: &mut InterpreterState,
    left: Value,
    right: Value,
) -> InterpreterResult<Value> {
    if let Some(result) = super::text_storage::concat_direct(state, left, right)? {
        return Ok(result);
    }
    let a = format_value_for_print(state, left);
    let b = format_value_for_print(state, right);
    super::text_storage::concat_strings(state, &a, &b)
}

/// CharToStr (0xCB) - Convert Char to string.
///
/// Encoding: opcode + dst + src
/// Effect: Converts a Char value (stored as Int codepoint) to a 1-character string.
pub(in super::super) fn handle_char_to_str(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let value = state.get_reg(src);

    // Get the character codepoint
    let codepoint = value.as_i64();

    // Convert to char (validate codepoint)
    let c = if (0..=0x10FFFF).contains(&codepoint) {
        char::from_u32(codepoint as u32).unwrap_or('\u{FFFD}')
    } else {
        '\u{FFFD}' // replacement character for invalid codepoints
    };

    let mut bytes = [0u8; 4];
    let result = super::string_helpers::alloc_string_value(state, c.encode_utf8(&mut bytes))?;
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
}
