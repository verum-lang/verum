//! String operation handlers for VBC interpreter.

use super::super::super::error::InterpreterResult;
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::format_value_for_print;
use super::bytecode_io::*;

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

    let result = match super::text_storage::concat_direct(state, a_value, b_value)? {
        Some(value) => value,
        None => {
            let a = format_value_for_print(state, a_value);
            let b = format_value_for_print(state, b_value);
            super::text_storage::concat_strings(state, &a, &b)?
        }
    };
    state.set_reg(dst, result);
    Ok(DispatchResult::Continue)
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
