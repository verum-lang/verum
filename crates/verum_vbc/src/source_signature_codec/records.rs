//! Executable images and general modules share declaration verification.
//! The former have a distinct magic and use the same bounded typed codec as
//! compiler metadata. Never infer the format by trying a second parser.

mod size;

use super::MAX_SOURCE_SIGNATURE_BYTES;
use crate::{VbcError, VbcResult};
use serde::{Serialize, de::DeserializeOwned};
use std::io;
use verum_ast::bounded_bincode::{decode_bounded, encode_bounded_into};
use verum_common::{List, Text};

pub(crate) const CACHE_MAGIC: [u8; 4] = *b"VEX1";
const MAX_DEPTH: usize = 128;
const LABEL: &str = "executable declaration";
const JSON_DEPTH_ERROR: &str = "source declaration exceeds JSON recursion limit";
const BYTE_ERROR: &str = "source declaration exceeds byte budget";

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Format {
    #[default]
    Module,
    Executable,
}

impl Format {
    pub(crate) fn magic(self) -> [u8; 4] {
        match self {
            Self::Module => crate::format::MAGIC,
            Self::Executable => CACHE_MAGIC,
        }
    }

    pub(super) fn encode<T: Serialize>(
        self,
        declaration: &T,
        validate: impl FnOnce(&T) -> Result<(), Text>,
    ) -> VbcResult<(List<u8>, usize)> {
        let mut bytes = List::new();
        let charge = self.encode_into(declaration, validate, &mut bytes)?;
        Ok((bytes, charge))
    }

    pub(super) fn encode_into<T: Serialize>(
        self,
        declaration: &T,
        validate: impl FnOnce(&T) -> Result<(), Text>,
        bytes: &mut List<u8>,
    ) -> VbcResult<usize> {
        bytes.clear();
        validate(declaration).map_err(|e| VbcError::Serialization(e.into_string()))?;
        let result = match self {
            Self::Module => canonical_json(declaration, Some(&mut *bytes)),
            Self::Executable => {
                encode_bounded_into(declaration, MAX_SOURCE_SIGNATURE_BYTES, MAX_DEPTH, LABEL, bytes)
                    .map_err(|e| VbcError::Serialization(e.into_string()))?;
                expanded_cost(declaration, bytes.len())
            }
        };
        result.map_err(|reason| {
            bytes.clear();
            VbcError::Serialization(reason)
        })
    }

    pub(super) fn decode<T: Serialize + DeserializeOwned>(
        self,
        bytes: &[u8],
        validate: impl FnOnce(&T) -> Result<(), Text>,
    ) -> VbcResult<(T, usize)> {
        if bytes.len() > MAX_SOURCE_SIGNATURE_BYTES {
            return Err(VbcError::Deserialization(BYTE_ERROR.into()));
        }
        let value = match self {
            Self::Module => serde_json::from_slice(bytes)
                .map_err(|e| VbcError::Deserialization(e.to_string()))?,
            Self::Executable => decode_bounded(bytes, MAX_SOURCE_SIGNATURE_BYTES, MAX_DEPTH, LABEL)
                .map_err(|e| VbcError::Deserialization(e.into_string()))?,
        };
        validate(&value).map_err(|e| VbcError::Deserialization(e.into_string()))?;
        let charge = match self {
            Self::Module => bytes.len(),
            Self::Executable => {
                expanded_cost(&value, bytes.len()).map_err(VbcError::Deserialization)?
            }
        };
        Ok((value, charge))
    }
}

// A smaller encoding must not make more work admissible. Measure canonical
// module bytes without materializing another declaration or trusting a size
// supplied by the producer. The table charges this once per use, including
// every reference to a shared definition.
fn expanded_cost(value: &impl Serialize, physical: usize) -> Result<usize, String> {
    let expanded = match size::measure(value) {
        Ok(bytes) => bytes,
        // Future schema extensions with JSON-specific representations
        // must pass the original bounded formatter. Never retry a limit.
        Err(size::Error::UseFormatter) => canonical_json(value, None)?,
        Err(error) => return Err(error.to_string()),
    };
    Ok(physical.max(expanded))
}

// Account for JSON containers at their actual emission sites. An externally
// tagged struct variant uses two objects but only one bincode depth level.
// serde_json's reader rejects the container that takes its budget to zero.
#[derive(Default)]
struct DeclarationFormatter {
    depth: usize,
}

impl DeclarationFormatter {
    fn enter(&mut self) -> io::Result<()> {
        if self.depth + 1 >= MAX_DEPTH {
            return Err(io::Error::other(JSON_DEPTH_ERROR));
        }
        self.depth += 1;
        Ok(())
    }
}

impl serde_json::ser::Formatter for DeclarationFormatter {
    fn begin_array<W: ?Sized + io::Write>(&mut self, out: &mut W) -> io::Result<()> {
        self.enter()?;
        out.write_all(b"[")
    }

    fn end_array<W: ?Sized + io::Write>(&mut self, out: &mut W) -> io::Result<()> {
        self.depth -= 1;
        out.write_all(b"]")
    }

    fn begin_object<W: ?Sized + io::Write>(&mut self, out: &mut W) -> io::Result<()> {
        self.enter()?;
        out.write_all(b"{")
    }

    fn end_object<W: ?Sized + io::Write>(&mut self, out: &mut W) -> io::Result<()> {
        self.depth -= 1;
        out.write_all(b"}")
    }

    fn write_raw_fragment<W: ?Sized + io::Write>(
        &mut self,
        out: &mut W,
        fragment: &str,
    ) -> io::Result<()> {
        if !verum_ast::source_implementation::json_nesting_depth_within(
            fragment.as_bytes(),
            MAX_DEPTH - 1 - self.depth,
        ) {
            return Err(io::Error::other(JSON_DEPTH_ERROR));
        }
        out.write_all(fragment.as_bytes())
    }
}

fn canonical_json(value: &impl Serialize, output: Option<&mut List<u8>>) -> Result<usize, String> {
    struct Counter<'a> {
        bytes: usize,
        output: Option<&'a mut List<u8>>,
    }
    impl io::Write for Counter<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if bytes.len() > MAX_SOURCE_SIGNATURE_BYTES - self.bytes {
                return Err(io::Error::other(BYTE_ERROR));
            }
            if let Some(output) = &mut self.output {
                output.extend_from_slice(bytes);
            }
            self.bytes += bytes.len();
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut counter = Counter { bytes: 0, output };
    value
        .serialize(&mut serde_json::Serializer::with_formatter(
            &mut counter,
            DeclarationFormatter::default(),
        ))
        .map_err(|e| e.to_string())?;
    Ok(counter.bytes)
}

#[cfg(test)]
#[path = "../../tests/format/declaration_size.rs"]
mod tests;
