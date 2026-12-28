//! A linked image can carry the same implementation syntax on many
//! receivers. Reuse only the result of the context-free envelope decoder.
//! Every application, scope, vtable and receiver still comes from its own
//! row. The separate cross-module archive index has stricter admission.

use super::{ProtocolImpl, Role, VbcResult};
use crate::{module::TypeTable, source_signature_codec::decode_implementation};
use verum_ast::source_implementation::AssociatedImplementationSource as Source;
use verum_common::Map;

// Bound the temporary index independently of the input's advertised row
// counts. A full table keeps answering existing entries. A new envelope
// still goes through the same checked decoder without entering the index.
const MAX_DISTINCT: usize = 8192;

#[derive(Clone, Copy)]
struct Position {
    descriptor: usize,
    row: usize,
}

// The key borrows both framed parts from the input. Neither a digest nor
// the byte length is the identity. Entries retain only physical coordinates
// in the ordered type stream, independent of type ID order and reallocation.
#[derive(Default)]
pub(super) struct Index<'wire> {
    positions: Map<(&'wire [u8], u8), Position>,
}

#[derive(Default)]
pub(super) enum Reader<'table, 'wire> {
    #[default]
    Isolated,
    Executable(&'table TypeTable, &'table mut Index<'wire>),
}

impl<'wire> Reader<'_, 'wire> {
    pub(super) fn decode(
        &mut self,
        wire: &'wire [u8],
        role: Role,
        earlier: &[ProtocolImpl],
    ) -> VbcResult<Source> {
        let Self::Executable(types, index) = self else {
            return decode_implementation(wire);
        };
        let key = (wire, role as u8);
        if let Some(pos) = index.positions.get(&key) {
            let row = if pos.descriptor == types.len() {
                earlier.get(pos.row)
            } else {
                types.get(pos.descriptor).and_then(|ty| match role {
                    Role::Protocol => ty.protocols.get(pos.row),
                    Role::Blanket => ty.blanket_implementations.get(pos.row),
                    Role::Inherent => None,
                })
            };
            if let Some(source) = row.and_then(|row| row.source_implementation.as_ref()) {
                return Ok(source.clone());
            }
        }

        let source = decode_implementation(wire)?;
        // The row must finish decoding before this reader can be called again.
        // Any error aborts the entire stream and drops its private index.
        if index.positions.len() < MAX_DISTINCT {
            index.positions.insert(
                key,
                Position {
                    descriptor: types.len(),
                    row: earlier.len(),
                },
            );
        }
        Ok(source)
    }
}
