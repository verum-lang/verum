//! Span-insensitive BLAKE3 AST hashing and module interface fingerprinting (T5636 / M4B).
//!
//! Provides two foundational primitives shared across incremental LSP and compiler caches:
//!
//! 1. [`hash_span_insensitive`]: A zero-allocation `serde::Serializer` that streams any
//!    serializable AST/IR structure directly into a `blake3::Hasher` while ignoring
//!    `verum_common::Span` structs and `verum_common::FileId` newtypes. Comments,
//!    whitespace, line-number shifts, and file-ID reassignment leave the digest identical.
//! 2. [`module_interface_fingerprint`]: Hashes a module's complete cross-module interface
//!    (exports, mounts, types, protocols, impl headers, method/function signatures,
//!    contracts, contexts, attributes, `@const`/`meta fn` bodies, const/static declarations,
//!    theorems/axioms) while omitting ordinary runtime function/method bodies.
//!
//! Callers with access to `verum_types::computational_properties::PropertyInferrer` MUST
//! fold the module's inferred function property table (`properties_hash`) into the final
//! cache key so changing an inferred-pure body to perform IO invalidates `pure fn` callers.

use std::fmt;

use serde::ser::{
    self, Serialize, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant,
    SerializeTuple, SerializeTupleStruct, SerializeTupleVariant, Serializer,
};
use verum_ast::{
    Attribute, Item, ItemKind, Module as AstModule,
    decl::{FunctionDecl, FunctionParamKind, ImplItemKind},
    ty::{Type, TypeKind},
};
use verum_common::Maybe;

/// Stream any `serde::Serialize` value into `hasher` while ignoring `Span` structs
/// and `FileId` newtypes so byte-offset/line-number shifts never bust caches.
pub fn hash_span_insensitive<T: Serialize + ?Sized>(hasher: &mut blake3::Hasher, value: &T) {
    let mut ser = Blake3Ser { hasher };
    let _ = value.serialize(&mut ser);
}

/// Compute a deterministic, span-insensitive 32-byte BLAKE3 fingerprint of a module's
/// declaration interface (omitting only ordinary runtime function/method bodies).
pub fn module_interface_fingerprint(module: &AstModule) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"verum-module-interface-v1\0");
    let stripped: Vec<Item> = module.items.iter().map(strip_runtime_body).collect();
    hash_span_insensitive(&mut hasher, &stripped);
    *hasher.finalize().as_bytes()
}

fn attrs_require_body(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        matches!(
            attr.name.as_str(),
            "const" | "meta" | "comptime" | "const_eval" | "macro"
        )
    })
}

fn return_type_requires_body(ret: &Maybe<Type>) -> bool {
    match ret {
        Maybe::Some(ty) => type_contains_inferred(ty),
        Maybe::None => false,
    }
}

fn type_contains_inferred(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Inferred => true,
        TypeKind::Reference { inner, .. }
        | TypeKind::CheckedReference { inner, .. }
        | TypeKind::UnsafeReference { inner, .. }
        | TypeKind::Pointer { inner, .. }
        | TypeKind::VolatilePointer { inner, .. }
        | TypeKind::Slice(inner)
        | TypeKind::Ownership { inner, .. }
        | TypeKind::GenRef { inner } => type_contains_inferred(inner),
        TypeKind::Array { element, .. } => type_contains_inferred(element),
        TypeKind::Tuple(elems) => elems.iter().any(type_contains_inferred),
        TypeKind::Generic { base, .. } => type_contains_inferred(base),
        TypeKind::Refined { base, .. } => type_contains_inferred(base),
        _ => false,
    }
}

fn type_contains_reference(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Reference { .. }
        | TypeKind::CheckedReference { .. }
        | TypeKind::UnsafeReference { .. }
        | TypeKind::Pointer { .. }
        | TypeKind::VolatilePointer { .. }
        | TypeKind::GenRef { .. } => true,
        TypeKind::Slice(inner) | TypeKind::Ownership { inner, .. } => type_contains_reference(inner),
        TypeKind::Array { element, .. } => type_contains_reference(element),
        TypeKind::Tuple(elems) => elems.iter().any(type_contains_reference),
        TypeKind::Generic { base, .. } | TypeKind::Refined { base, .. } => {
            type_contains_reference(base)
        }
        _ => false,
    }
}

fn is_plain_scalar_return(ret: &Maybe<Type>) -> bool {
    match ret {
        Maybe::None => true,
        Maybe::Some(ty) => matches!(
            ty.kind,
            TypeKind::Unit
                | TypeKind::Never
                | TypeKind::Bool
                | TypeKind::Int
                | TypeKind::Float
                | TypeKind::Char
                | TypeKind::Text
        ),
    }
}

fn param_carries_reference(kind: &FunctionParamKind) -> bool {
    match kind {
        FunctionParamKind::SelfRef
        | FunctionParamKind::SelfRefMut
        | FunctionParamKind::SelfRefChecked
        | FunctionParamKind::SelfRefCheckedMut
        | FunctionParamKind::SelfRefUnsafe
        | FunctionParamKind::SelfRefUnsafeMut => true,
        FunctionParamKind::Regular { ty, .. } => type_contains_reference(ty),
        _ => false,
    }
}

/// Conservatively keep a function body in the interface fingerprint whenever
/// cross-module borrow/returned-loan checking (`reference_origin`) may inspect
/// the callee body to determine which parameter a returned reference or stored
/// loan borrows from.
fn function_may_expose_body_loans(func: &FunctionDecl) -> bool {
    if let Maybe::Some(ret) = &func.return_type {
        if type_contains_reference(ret) {
            return true;
        }
    }
    !is_plain_scalar_return(&func.return_type)
        && func
            .params
            .iter()
            .any(|p| param_carries_reference(&p.kind))
}

fn can_strip_fn_body(func: &FunctionDecl, item_attrs: &[Attribute], extra_attrs: &[Attribute]) -> bool {
    !func.is_meta
        && func.stage_level == 0
        && !attrs_require_body(item_attrs)
        && !attrs_require_body(extra_attrs)
        && !return_type_requires_body(&func.return_type)
        && !function_may_expose_body_loans(func)
}

fn strip_runtime_body(item: &Item) -> Item {
    let mut cloned = item.clone();
    match &mut cloned.kind {
        ItemKind::Function(func) => {
            if can_strip_fn_body(func, &item.attributes, &[]) {
                func.body = Maybe::None;
            }
        }
        ItemKind::Impl(imp) => {
            for impl_item in imp.items.iter_mut() {
                if let ImplItemKind::Function(func) = &mut impl_item.kind {
                    if can_strip_fn_body(func, &impl_item.attributes, &item.attributes) {
                        func.body = Maybe::None;
                    }
                }
            }
        }
        ItemKind::Module(mod_decl) => {
            if let Maybe::Some(inner) = &mut mod_decl.items {
                for child in inner.iter_mut() {
                    *child = strip_runtime_body(child);
                }
            }
        }
        _ => {}
    }
    cloned
}

// ============================================================================
// Zero-allocation span-ignoring BLAKE3 serde::Serializer
// ============================================================================

#[derive(Debug)]
struct HashSerError;

impl fmt::Display for HashSerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blake3 serialization error")
    }
}

impl std::error::Error for HashSerError {}

impl ser::Error for HashSerError {
    fn custom<T: fmt::Display>(_msg: T) -> Self {
        Self
    }
}

struct Blake3Ser<'a> {
    hasher: &'a mut blake3::Hasher,
}

impl<'a> Blake3Ser<'a> {
    #[inline]
    fn tag(&mut self, tag: u8) {
        self.hasher.update(&[tag]);
    }

    #[inline]
    fn write_len(&mut self, len: usize) {
        self.hasher.update(&(len as u64).to_le_bytes());
    }

    #[inline]
    fn write_str(&mut self, s: &str) {
        self.write_len(s.len());
        self.hasher.update(s.as_bytes());
    }
}

enum StructSer<'a> {
    Active(&'a mut blake3::Hasher),
    Skip,
}

impl SerializeStruct for StructSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        if let Self::Active(hasher) = self {
            let mut ser = Blake3Ser { hasher };
            ser.tag(0xF1);
            ser.write_str(key);
            value.serialize(&mut ser)?;
        }
        Ok(())
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        if let Self::Active(hasher) = self {
            hasher.update(&[0xF2]);
        }
        Ok(())
    }
}

struct SeqSer<'a> {
    hasher: &'a mut blake3::Hasher,
}

impl SerializeSeq for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xE1);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xE2]);
        Ok(())
    }
}

impl SerializeTuple for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xE3);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xE4]);
        Ok(())
    }
}

impl SerializeTupleStruct for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xE5);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xE6]);
        Ok(())
    }
}

impl SerializeTupleVariant for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xE7);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xE8]);
        Ok(())
    }
}

impl SerializeMap for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xD1);
        key.serialize(&mut ser)
    }

    fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xD2);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xD3]);
        Ok(())
    }
}

impl SerializeStructVariant for SeqSer<'_> {
    type Ok = ();
    type Error = HashSerError;

    fn serialize_field<T: ?Sized + Serialize>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        let mut ser = Blake3Ser { hasher: self.hasher };
        ser.tag(0xC1);
        ser.write_str(key);
        value.serialize(&mut ser)
    }

    fn end(self) -> Result<Self::Ok, Self::Error> {
        self.hasher.update(&[0xC2]);
        Ok(())
    }
}

impl<'a> Serializer for &'a mut Blake3Ser<'_> {
    type Ok = ();
    type Error = HashSerError;

    type SerializeSeq = SeqSer<'a>;
    type SerializeTuple = SeqSer<'a>;
    type SerializeTupleStruct = SeqSer<'a>;
    type SerializeTupleVariant = SeqSer<'a>;
    type SerializeMap = SeqSer<'a>;
    type SerializeStruct = StructSer<'a>;
    type SerializeStructVariant = SeqSer<'a>;

    fn serialize_bool(self, v: bool) -> Result<(), Self::Error> {
        self.tag(0x01);
        self.hasher.update(&[u8::from(v)]);
        Ok(())
    }

    fn serialize_i8(self, v: i8) -> Result<(), Self::Error> {
        self.tag(0x02);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_i16(self, v: i16) -> Result<(), Self::Error> {
        self.tag(0x03);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_i32(self, v: i32) -> Result<(), Self::Error> {
        self.tag(0x04);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_i64(self, v: i64) -> Result<(), Self::Error> {
        self.tag(0x05);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_i128(self, v: i128) -> Result<(), Self::Error> {
        self.tag(0x06);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_u8(self, v: u8) -> Result<(), Self::Error> {
        self.tag(0x07);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_u16(self, v: u16) -> Result<(), Self::Error> {
        self.tag(0x08);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_u32(self, v: u32) -> Result<(), Self::Error> {
        self.tag(0x09);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_u64(self, v: u64) -> Result<(), Self::Error> {
        self.tag(0x0A);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_u128(self, v: u128) -> Result<(), Self::Error> {
        self.tag(0x0B);
        self.hasher.update(&v.to_le_bytes());
        Ok(())
    }

    fn serialize_f32(self, v: f32) -> Result<(), Self::Error> {
        self.tag(0x0C);
        self.hasher.update(&v.to_bits().to_le_bytes());
        Ok(())
    }

    fn serialize_f64(self, v: f64) -> Result<(), Self::Error> {
        self.tag(0x0D);
        self.hasher.update(&v.to_bits().to_le_bytes());
        Ok(())
    }

    fn serialize_char(self, v: char) -> Result<(), Self::Error> {
        self.tag(0x0E);
        self.hasher.update(&(v as u32).to_le_bytes());
        Ok(())
    }

    fn serialize_str(self, v: &str) -> Result<(), Self::Error> {
        self.tag(0x0F);
        self.write_str(v);
        Ok(())
    }

    fn serialize_bytes(self, v: &[u8]) -> Result<(), Self::Error> {
        self.tag(0x10);
        self.write_len(v.len());
        self.hasher.update(v);
        Ok(())
    }

    fn serialize_none(self) -> Result<(), Self::Error> {
        self.tag(0x11);
        Ok(())
    }

    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<(), Self::Error> {
        self.tag(0x12);
        value.serialize(self)
    }

    fn serialize_unit(self) -> Result<(), Self::Error> {
        self.tag(0x13);
        Ok(())
    }

    fn serialize_unit_struct(self, name: &'static str) -> Result<(), Self::Error> {
        self.tag(0x14);
        self.write_str(name);
        Ok(())
    }

    fn serialize_unit_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
    ) -> Result<(), Self::Error> {
        self.tag(0x15);
        self.write_str(name);
        self.hasher.update(&variant_index.to_le_bytes());
        self.write_str(variant);
        Ok(())
    }

    fn serialize_newtype_struct<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        if name == "FileId" {
            self.tag(0x16);
            self.write_str("FileId");
            return Ok(());
        }
        self.tag(0x17);
        self.write_str(name);
        value.serialize(self)
    }

    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        self.tag(0x18);
        self.write_str(name);
        self.hasher.update(&variant_index.to_le_bytes());
        self.write_str(variant);
        value.serialize(self)
    }

    fn serialize_seq(self, len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        self.tag(0x19);
        if let Some(n) = len {
            self.write_len(n);
        }
        Ok(SeqSer { hasher: self.hasher })
    }

    fn serialize_tuple(self, len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        self.tag(0x1A);
        self.write_len(len);
        Ok(SeqSer { hasher: self.hasher })
    }

    fn serialize_tuple_struct(
        self,
        name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        self.tag(0x1B);
        self.write_str(name);
        self.write_len(len);
        Ok(SeqSer { hasher: self.hasher })
    }

    fn serialize_tuple_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        self.tag(0x1C);
        self.write_str(name);
        self.hasher.update(&variant_index.to_le_bytes());
        self.write_str(variant);
        self.write_len(len);
        Ok(SeqSer { hasher: self.hasher })
    }

    fn serialize_map(self, len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        self.tag(0x1D);
        if let Some(n) = len {
            self.write_len(n);
        }
        Ok(SeqSer { hasher: self.hasher })
    }

    fn serialize_struct(
        self,
        name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        if name == "Span" {
            self.tag(0x1E);
            return Ok(StructSer::Skip);
        }
        self.tag(0x1F);
        self.write_str(name);
        self.write_len(len);
        Ok(StructSer::Active(self.hasher))
    }

    fn serialize_struct_variant(
        self,
        name: &'static str,
        variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        self.tag(0x20);
        self.write_str(name);
        self.hasher.update(&variant_index.to_le_bytes());
        self.write_str(variant);
        self.write_len(len);
        Ok(SeqSer { hasher: self.hasher })
    }
}
