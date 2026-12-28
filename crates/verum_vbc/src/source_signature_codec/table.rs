//! VBC 2.156. The first occurrence defines a signature. Indices count only
//! definitions, in physical function-table order, never function IDs. Later
//! occurrences name a completed entry and carry its exact payload fingerprint.
//! A reference cannot define another reference, cross a table or change role.

use crate::{
    encoding::{decode_u8, decode_u32, encode_u32},
    error::{VbcError, VbcResult},
};
use std::{ops::Range, sync::Arc};
use verum_ast::FunctionDecl;
use verum_common::{List, Map, Set};

const ABSENT: u8 = 0;
// Tag 1 was the old unindexed payload. Never accept it on the new wire.
const FREE: u8 = 2;
const METHOD: u8 = 3;
const REFERENCE: u8 = 4;
const ARITY: &str = "source signature parameter arity mismatch";
const BUDGET: &str = "source signature table exceeds expanded byte budget";

// A tiny physical table could otherwise cause repeated processing of a
// one-MiB declaration for every one of a million rows. Charge both first
// uses and repeats, in addition to the per-payload byte and nesting limits.
const MAX_EXPANDED_BYTES: usize = 1 << 30;

#[derive(Default)]
struct Budget(usize);

impl Budget {
    fn charge(&mut self, bytes: usize) -> Result<(), &'static str> {
        self.0 = self
            .0
            .checked_add(bytes)
            .filter(|&n| n <= MAX_EXPANDED_BYTES)
            .ok_or(BUDGET)?;
        Ok(())
    }
}

#[derive(Default)]
pub(crate) struct Writer {
    format: super::Format,
    // Only the final output owns definitions. Reuse this buffer for both
    // unique and repeated signatures without storing references into it.
    scratch: List<u8>,
    // Borrow already-written bytes via offsets, even if the output relocates.
    entries: Map<(bool, blake3::Hash), (u32, Range<usize>)>,
    budget: Budget,
}

impl Writer {
    pub(crate) fn new(format: super::Format) -> Self {
        Self {
            format,
            ..Self::default()
        }
    }

    pub(crate) fn write(
        &mut self,
        output: &mut Vec<u8>,
        signature: Option<&FunctionDecl>,
        is_method: bool,
        arity: usize,
    ) -> VbcResult<()> {
        let Some(signature) = signature else {
            output.push(ABSENT);
            return Ok(());
        };
        if signature.params.len() != arity {
            return Err(VbcError::Serialization(ARITY.into()));
        }
        let charge = super::encode_into(signature, is_method, self.format, &mut self.scratch)?;
        let bytes = self.scratch.as_slice();
        self.budget
            .charge(charge)
            .map_err(|e| VbcError::Serialization(e.into()))?;
        let digest = blake3::hash(bytes);
        let key = (is_method, digest);
        if let Some((index, range)) = self.entries.get(&key) {
            // Hash equality alone never authorizes sharing two declarations.
            if output.get(range.clone()) != Some(bytes) {
                return Err(VbcError::Serialization(
                    "source signature identity collision".into(),
                ));
            }
            output.push(REFERENCE);
            encode_u32(*index, output);
            output.extend_from_slice(digest.as_bytes());
        } else {
            // Each insertion charges a nonempty declaration against the
            // one-GiB budget, so both the index and length fit in u32.
            let index = self.entries.len() as u32;
            output.push(if is_method { METHOD } else { FREE });
            encode_u32(bytes.len() as u32, output);
            let start = output.len();
            output.extend_from_slice(bytes);
            self.entries.insert(key, (index, start..output.len()));
        }
        Ok(())
    }
}

struct Definition {
    decl: Arc<FunctionDecl>,
    is_method: bool,
    digest: blake3::Hash,
    bytes: usize,
}

#[derive(Default)]
pub(crate) struct Reader {
    format: super::Format,
    entries: List<Definition>,
    seen: Set<(bool, blake3::Hash)>,
    budget: Budget,
}

fn invalid(message: &str) -> VbcError {
    VbcError::Deserialization(message.into())
}

impl Reader {
    pub(crate) fn new(format: super::Format) -> Self {
        Self {
            format,
            ..Self::default()
        }
    }

    pub(crate) fn read(
        &mut self,
        data: &[u8],
        pos: &mut usize,
        is_method: bool,
        arity: usize,
    ) -> VbcResult<Option<Arc<FunctionDecl>>> {
        let tag = decode_u8(data, pos)?;
        let decl = match tag {
            ABSENT => return Ok(None),
            FREE | METHOD => {
                if is_method != (tag == METHOD) {
                    return Err(invalid("source signature definition role mismatch"));
                }
                let len = decode_u32(data, pos)? as usize;
                if len > super::MAX_SOURCE_SIGNATURE_BYTES {
                    return Err(invalid("source signature exceeds byte budget"));
                }
                let end = pos
                    .checked_add(len)
                    .filter(|&n| n <= data.len())
                    .ok_or_else(|| invalid("truncated source signature"))?;
                self.budget.charge(len).map_err(invalid)?;
                let bytes = &data[*pos..end];
                let (decl, charge) = super::decode(bytes, is_method, self.format)?;
                self.budget.charge(charge - len).map_err(invalid)?;
                let decl = Arc::new(decl);
                if decl.params.len() != arity {
                    return Err(invalid(ARITY));
                }
                let digest = blake3::hash(bytes);
                if !self.seen.insert((is_method, digest)) {
                    return Err(invalid("duplicate source signature definition"));
                }
                self.entries.push(Definition {
                    decl: Arc::clone(&decl),
                    is_method,
                    digest,
                    bytes: charge,
                });
                *pos = end;
                decl
            }
            REFERENCE => {
                let index = decode_u32(data, pos)? as usize;
                let row = self
                    .entries
                    .get(index)
                    .ok_or_else(|| invalid("undefined source signature index"))?;
                if row.is_method != is_method {
                    return Err(invalid("source signature reference role mismatch"));
                }
                let end = pos
                    .checked_add(blake3::OUT_LEN)
                    .filter(|&n| n <= data.len())
                    .ok_or_else(|| invalid("truncated source signature identity"))?;
                if &data[*pos..end] != row.digest.as_bytes() {
                    return Err(invalid("source signature reference identity mismatch"));
                }
                if row.decl.params.len() != arity {
                    return Err(invalid(ARITY));
                }
                self.budget.charge(row.bytes).map_err(invalid)?;
                *pos = end;
                Arc::clone(&row.decl)
            }
            _ => return Err(invalid("invalid source signature table tag")),
        };
        Ok(Some(decl))
    }
}

#[cfg(test)]
#[path = "../../tests/format/signature_table_budget.rs"]
mod tests;
