//! Materialize the source locations published by the active VBC call stack.

use super::super::alloc_list_from_values;
use super::{heap_helpers::alloc_declared_record, string_helpers::alloc_string_value};
use crate::interpreter::{
    error::{InterpreterError, InterpreterResult},
    state::InterpreterState,
};
use crate::{
    types::{TypeId, TypeKind},
    value::Value,
};
use verum_common::{List, Text};

const ERROR_MODULE: &str = "core.base.error";

pub(super) const CAPTURE: &str = "core.base.error.Backtrace.capture";

fn core_record(state: &InterpreterState, name: &str, fields: &[&str]) -> InterpreterResult<TypeId> {
    let module = &state.module;
    let mut matches = module.types.iter().filter(|ty| {
        let owner = ty
            .origin_module
            .map_or(Some(module.name.as_str()), |id| module.get_string(id));
        let Some(declaration) = module.get_string(ty.name) else {
            return false;
        };
        ty.kind == TypeKind::Record
            && owner == Some(ERROR_MODULE)
            && (declaration == name || declaration.rsplit_once('.') == Some((ERROR_MODULE, name)))
    });
    match (matches.next(), matches.next()) {
        (Some(record), None)
            if record
                .fields
                .iter()
                .map(|field| module.get_string(field.name))
                .eq(fields.iter().copied().map(Some)) =>
        {
            Ok(record.id)
        }
        _ => Err(InterpreterError::InvalidOperand {
            message: format!("stack capture requires the declaration of core.base.error.{name}"),
        }),
    }
}

pub(super) fn capture_frames(state: &mut InterpreterState) -> InterpreterResult<Value> {
    let frame_type = core_record(state, "StackFrame", &["function", "file", "line", "column"])?;
    let stack = state.call_stack.stack_trace();
    let mut frames = List::with_capacity(stack.len());
    for (index, (function, pc)) in stack.into_iter().enumerate() {
        let name = state
            .module
            .get_function(function)
            .and_then(|f| state.module.get_string(f.name))
            .ok_or_else(|| InterpreterError::InvalidOperand {
                message: format!("missing function #{} in captured stack", function.0),
            })?;
        if index == 0 && name == CAPTURE {
            continue;
        }
        let name = Text::from(name);
        let (file, line, column) =
            state
                .module
                .source_before_resume(function, pc)
                .unwrap_or(("<unknown>", 0, 0));
        let file = Text::from(file);
        let fields = [
            alloc_string_value(state, name.as_str())?,
            alloc_string_value(state, file.as_str())?,
            Value::from_i64(i64::from(line)),
            Value::from_i64(i64::from(column)),
        ];
        frames.push(alloc_declared_record(state, frame_type, &fields)?);
    }
    alloc_list_from_values(state, frames.as_slice())
}

/// Older archives carry the empty source body of the standard capture method.
pub(super) fn legacy_backtrace(state: &mut InterpreterState) -> InterpreterResult<Value> {
    let backtrace = core_record(state, "Backtrace", &["frames"])?;
    let frames = capture_frames(state)?;
    alloc_declared_record(state, backtrace, &[frames])
}
