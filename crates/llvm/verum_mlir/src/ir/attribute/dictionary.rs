use super::{Attribute, AttributeLike};
use crate::{Context, Error, StringRef, ir::Identifier};
use verum_mlir_sys::{
    MlirAttribute, mlirDictionaryAttrGet, mlirDictionaryAttrGetElement,
    mlirDictionaryAttrGetElementByName, mlirDictionaryAttrGetNumElements, mlirNamedAttributeGet,
};

/// A context-owned dictionary of named MLIR attributes.
#[derive(Clone, Copy, Hash)]
pub struct DictionaryAttribute<'c> {
    attribute: Attribute<'c>,
}

impl<'c> DictionaryAttribute<'c> {
    /// Reject foreign contexts and duplicate identifiers before calling MLIR.
    pub fn new(
        context: &'c Context,
        elements: &[(Identifier<'c>, Attribute<'c>)],
    ) -> Result<Self, Error> {
        let mut named = elements
            .iter()
            .map(|(key, value)| {
                if key.context() != *context || value.context() != *context {
                    return Err(Error::InvalidDictionary(
                        "attribute belongs to another context",
                    ));
                }
                // SAFETY: both handles are valid in the same live context.
                Ok(unsafe { mlirNamedAttributeGet(key.to_raw(), value.to_raw()) })
            })
            .collect::<Result<Box<[_]>, Error>>()?;
        // Identifiers are interned per context. MLIR canonicalizes the final
        // dictionary in lexical order regardless of the incoming order.
        named.sort_unstable_by_key(|pair| pair.name.ptr);
        if named
            .windows(2)
            .any(|pair| pair[0].name.ptr == pair[1].name.ptr)
        {
            return Err(Error::InvalidDictionary("duplicate attribute name"));
        }
        // SAFETY: the slice contains unique names and live values. MLIR
        // copies the list into storage owned by the context.
        Ok(unsafe {
            Self::from_raw(mlirDictionaryAttrGet(
                context.to_raw(),
                named.len() as isize,
                named.as_ptr(),
            ))
        })
    }

    /// Number of entries.
    pub fn len(&self) -> usize {
        // SAFETY: the type check guarantees a dictionary.
        unsafe { mlirDictionaryAttrGetNumElements(self.to_raw()) as usize }
    }

    /// Whether the dictionary has no entries.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Read an entry in MLIR's canonical order.
    pub fn element(&self, index: usize) -> Result<(Identifier<'c>, Attribute<'c>), Error> {
        if index >= self.len() {
            return Err(Error::PositionOutOfBounds {
                name: "dictionary element",
                value: self.to_string(),
                index,
            });
        }
        // SAFETY: the index is valid and both handles share the context lifetime.
        unsafe {
            let pair = mlirDictionaryAttrGetElement(self.to_raw(), index as isize);
            Ok((
                Identifier::from_raw(pair.name),
                Attribute::from_raw(pair.attribute),
            ))
        }
    }

    /// Look up an entry by name.
    pub fn element_by_name(&self, name: &str) -> Option<Attribute<'c>> {
        // SAFETY: MLIR borrows name for the call. A null result means absent.
        unsafe {
            Attribute::from_option_raw(mlirDictionaryAttrGetElementByName(
                self.to_raw(),
                StringRef::new(name).to_raw(),
            ))
        }
    }
}

attribute_traits!(DictionaryAttribute, is_dictionary, "dictionary");
