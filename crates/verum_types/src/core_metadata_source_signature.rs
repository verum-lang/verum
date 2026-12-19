//! Bounded wire adapter for the typed declaration carrier inside a sidecar.
//!
//! Human-readable formats (JSON fixtures and diagnostics) preserve JSON framing.
//! Binary sidecars (Schema v50 / M2C-5, T5591) use depth-bounded bincode with
//! explicit byte-budget and recursion-depth guards checked BEFORE constructing
//! any AST node, avoiding `stacker` and ~100+ MB of verbose JSON overhead.
use bincode::Options;
use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{
        self, DeserializeSeed, EnumAccess, Error as _, MapAccess, SeqAccess, VariantAccess, Visitor,
    },
    ser::{
        self, Error as _, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant,
        SerializeTuple, SerializeTupleStruct, SerializeTupleVariant,
    },
};
use verum_ast::{FunctionDecl, TypeDecl};
use verum_common::Text;

const MAX_SIGNATURE_BYTES: usize = 1024 * 1024;
const MAX_SIGNATURE_DEPTH: usize = 128;

pub(super) trait Declaration: serde::Serialize + serde::de::DeserializeOwned {
    fn validate(&self) -> Result<(), Text>;
}
impl Declaration for FunctionDecl {
    fn validate(&self) -> Result<(), Text> {
        // This field is decoded before its containing descriptor is available.
        // Descriptor admission checks the actual parent after structural validation.
        verum_ast::source_signature::validate_source_signature(
            self,
            (verum_ast::source_signature::checked_static_borrowed_parameter_results(self).is_some()
                || verum_ast::source_signature::checked_implementation_parameter_results(self)
                    .is_some()),
        )
    }
}
impl Declaration for TypeDecl {
    fn validate(&self) -> Result<(), Text> {
        verum_ast::source_signature::validate_source_type_declaration(self)
    }
}

fn parse_json<T: Declaration>(payload: &str) -> Result<T, Text> {
    if payload.len() > MAX_SIGNATURE_BYTES {
        return Err("metadata source signature exceeds its byte budget".into());
    }
    // JSON's recursion guard remains enabled, before constructing the AST.
    let signature: T = serde_json::from_str(payload)
        .map_err(|error| Text::from(format!("invalid metadata source signature: {error}")))?;
    signature.validate()?;
    Ok(signature)
}

fn binary_options() -> impl Options + Copy {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .with_limit(MAX_SIGNATURE_BYTES as u64)
}

fn parse_binary<T: Declaration>(payload: &[u8]) -> Result<T, Text> {
    if payload.len() > MAX_SIGNATURE_BYTES {
        return Err("metadata source signature exceeds its byte budget".into());
    }
    let mut cursor = std::io::Cursor::new(payload);
    let mut de = bincode::Deserializer::with_reader(&mut cursor, binary_options());
    let signature: T = T::deserialize(DepthLimitedDeserializer {
        inner: &mut de,
        remaining: MAX_SIGNATURE_DEPTH,
    })
    .map_err(|error| Text::from(format!("invalid metadata source signature: {error}")))?;
    if cursor.position() as usize != payload.len() {
        return Err("invalid metadata source signature: trailing bytes".into());
    }
    signature.validate()?;
    Ok(signature)
}

fn encode_binary<T: Declaration>(signature: &T) -> Result<Vec<u8>, Text> {
    signature.validate()?;
    let mut buf = Vec::with_capacity(256);
    {
        let mut ser = bincode::Serializer::new(&mut buf, binary_options());
        signature
            .serialize(DepthLimitedSerializer {
                inner: &mut ser,
                remaining: MAX_SIGNATURE_DEPTH,
            })
            .map_err(|error| Text::from(format!("invalid metadata source signature: {error}")))?;
    }
    if buf.len() > MAX_SIGNATURE_BYTES {
        return Err("metadata source signature exceeds its byte budget".into());
    }
    Ok(buf)
}

pub(super) fn serialize<T: Declaration, S: Serializer>(
    signature: &Option<T>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let Some(signature) = signature else {
        return serializer.serialize_none();
    };
    if serializer.is_human_readable() {
        signature.validate().map_err(S::Error::custom)?;
        let payload = serde_json::to_string(signature).map_err(S::Error::custom)?;
        if payload.len() > MAX_SIGNATURE_BYTES {
            return Err(S::Error::custom(
                "metadata source signature exceeds its byte budget",
            ));
        }
        if !verum_ast::source_implementation::json_nesting_depth_within(
            payload.as_bytes(),
            MAX_SIGNATURE_DEPTH,
        ) {
            return Err(S::Error::custom(
                "invalid metadata source signature: recursion limit exceeded",
            ));
        }
        return serializer.serialize_some(&payload);
    }
    let payload = encode_binary(signature).map_err(S::Error::custom)?;
    serializer.serialize_some(&payload)
}

pub(super) fn deserialize<'de, T: Declaration, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<Option<T>, D::Error> {
    if deserializer.is_human_readable() {
        let payload = Option::<Text>::deserialize(deserializer)?;
        return payload
            .as_ref()
            .map(|payload| parse_json(payload).map_err(D::Error::custom))
            .transpose();
    }
    let payload = Option::<Vec<u8>>::deserialize(deserializer)?;
    payload
        .as_deref()
        .map(|payload| parse_binary(payload).map_err(D::Error::custom))
        .transpose()
}

// ============================================================================
// Bounded-Depth Binary Deserializer (checks nesting BEFORE AST construction)
// ============================================================================

struct DepthLimitedDeserializer<D> {
    inner: D,
    remaining: usize,
}

impl<D> DepthLimitedDeserializer<D> {
    #[inline]
    fn enter<E: de::Error>(&self) -> Result<usize, E> {
        self.remaining
            .checked_sub(1)
            .ok_or_else(|| E::custom("recursion limit exceeded"))
    }
}

struct DepthVisitor<V> {
    inner: V,
    remaining: usize,
}

impl<'de, V: Visitor<'de>> Visitor<'de> for DepthVisitor<V> {
    type Value = V::Value;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.expecting(f)
    }

    fn visit_bool<E: de::Error>(self, v: bool) -> Result<Self::Value, E> { self.inner.visit_bool(v) }
    fn visit_i8<E: de::Error>(self, v: i8) -> Result<Self::Value, E> { self.inner.visit_i8(v) }
    fn visit_i16<E: de::Error>(self, v: i16) -> Result<Self::Value, E> { self.inner.visit_i16(v) }
    fn visit_i32<E: de::Error>(self, v: i32) -> Result<Self::Value, E> { self.inner.visit_i32(v) }
    fn visit_i64<E: de::Error>(self, v: i64) -> Result<Self::Value, E> { self.inner.visit_i64(v) }
    fn visit_i128<E: de::Error>(self, v: i128) -> Result<Self::Value, E> { self.inner.visit_i128(v) }
    fn visit_u8<E: de::Error>(self, v: u8) -> Result<Self::Value, E> { self.inner.visit_u8(v) }
    fn visit_u16<E: de::Error>(self, v: u16) -> Result<Self::Value, E> { self.inner.visit_u16(v) }
    fn visit_u32<E: de::Error>(self, v: u32) -> Result<Self::Value, E> { self.inner.visit_u32(v) }
    fn visit_u64<E: de::Error>(self, v: u64) -> Result<Self::Value, E> { self.inner.visit_u64(v) }
    fn visit_u128<E: de::Error>(self, v: u128) -> Result<Self::Value, E> { self.inner.visit_u128(v) }
    fn visit_f32<E: de::Error>(self, v: f32) -> Result<Self::Value, E> { self.inner.visit_f32(v) }
    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Self::Value, E> { self.inner.visit_f64(v) }
    fn visit_char<E: de::Error>(self, v: char) -> Result<Self::Value, E> { self.inner.visit_char(v) }
    fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> { self.inner.visit_str(v) }
    fn visit_borrowed_str<E: de::Error>(self, v: &'de str) -> Result<Self::Value, E> { self.inner.visit_borrowed_str(v) }
    fn visit_string<E: de::Error>(self, v: String) -> Result<Self::Value, E> { self.inner.visit_string(v) }
    fn visit_bytes<E: de::Error>(self, v: &[u8]) -> Result<Self::Value, E> { self.inner.visit_bytes(v) }
    fn visit_borrowed_bytes<E: de::Error>(self, v: &'de [u8]) -> Result<Self::Value, E> { self.inner.visit_borrowed_bytes(v) }
    fn visit_byte_buf<E: de::Error>(self, v: Vec<u8>) -> Result<Self::Value, E> { self.inner.visit_byte_buf(v) }
    fn visit_none<E: de::Error>(self) -> Result<Self::Value, E> { self.inner.visit_none() }
    fn visit_unit<E: de::Error>(self) -> Result<Self::Value, E> { self.inner.visit_unit() }

    fn visit_some<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.inner.visit_some(DepthLimitedDeserializer {
            inner: deserializer,
            remaining: self.remaining,
        })
    }

    fn visit_newtype_struct<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.inner.visit_newtype_struct(DepthLimitedDeserializer {
            inner: deserializer,
            remaining: self.remaining,
        })
    }

    fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
        self.inner.visit_seq(DepthSeqAccess {
            inner: seq,
            remaining: self.remaining,
        })
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
        self.inner.visit_map(DepthMapAccess {
            inner: map,
            remaining: self.remaining,
        })
    }

    fn visit_enum<A: EnumAccess<'de>>(self, data: A) -> Result<Self::Value, A::Error> {
        self.inner.visit_enum(DepthEnumAccess {
            inner: data,
            remaining: self.remaining,
        })
    }
}

struct DepthSeed<T> {
    seed: T,
    remaining: usize,
}

impl<'de, T: DeserializeSeed<'de>> DeserializeSeed<'de> for DepthSeed<T> {
    type Value = T::Value;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.seed.deserialize(DepthLimitedDeserializer {
            inner: deserializer,
            remaining: self.remaining,
        })
    }
}

struct DepthSeqAccess<A> {
    inner: A,
    remaining: usize,
}

impl<'de, A: SeqAccess<'de>> SeqAccess<'de> for DepthSeqAccess<A> {
    type Error = A::Error;

    fn next_element_seed<T: DeserializeSeed<'de>>(
        &mut self,
        seed: T,
    ) -> Result<Option<T::Value>, Self::Error> {
        self.inner.next_element_seed(DepthSeed {
            seed,
            remaining: self.remaining,
        })
    }

    fn size_hint(&self) -> Option<usize> {
        self.inner.size_hint()
    }
}

struct DepthMapAccess<A> {
    inner: A,
    remaining: usize,
}

impl<'de, A: MapAccess<'de>> MapAccess<'de> for DepthMapAccess<A> {
    type Error = A::Error;

    fn next_key_seed<K: DeserializeSeed<'de>>(
        &mut self,
        seed: K,
    ) -> Result<Option<K::Value>, Self::Error> {
        self.inner.next_key_seed(DepthSeed {
            seed,
            remaining: self.remaining,
        })
    }

    fn next_value_seed<V: DeserializeSeed<'de>>(
        &mut self,
        seed: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner.next_value_seed(DepthSeed {
            seed,
            remaining: self.remaining,
        })
    }

    fn size_hint(&self) -> Option<usize> {
        self.inner.size_hint()
    }
}

struct DepthEnumAccess<A> {
    inner: A,
    remaining: usize,
}

impl<'de, A: EnumAccess<'de>> EnumAccess<'de> for DepthEnumAccess<A> {
    type Error = A::Error;
    type Variant = DepthVariantAccess<A::Variant>;

    fn variant_seed<V: DeserializeSeed<'de>>(
        self,
        seed: V,
    ) -> Result<(V::Value, Self::Variant), Self::Error> {
        let (val, variant) = self.inner.variant_seed(DepthSeed {
            seed,
            remaining: self.remaining,
        })?;
        Ok((
            val,
            DepthVariantAccess {
                inner: variant,
                remaining: self.remaining,
            },
        ))
    }
}

struct DepthVariantAccess<A> {
    inner: A,
    remaining: usize,
}

impl<'de, A: VariantAccess<'de>> VariantAccess<'de> for DepthVariantAccess<A> {
    type Error = A::Error;

    fn unit_variant(self) -> Result<(), Self::Error> {
        self.inner.unit_variant()
    }

    fn newtype_variant_seed<T: DeserializeSeed<'de>>(
        self,
        seed: T,
    ) -> Result<T::Value, Self::Error> {
        self.inner.newtype_variant_seed(DepthSeed {
            seed,
            remaining: self.remaining,
        })
    }

    fn tuple_variant<V: Visitor<'de>>(
        self,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner.tuple_variant(
            len,
            DepthVisitor {
                inner: visitor,
                remaining: self.remaining,
            },
        )
    }

    fn struct_variant<V: Visitor<'de>>(
        self,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner.struct_variant(
            fields,
            DepthVisitor {
                inner: visitor,
                remaining: self.remaining,
            },
        )
    }
}

impl<'de, D: Deserializer<'de>> Deserializer<'de> for DepthLimitedDeserializer<D> {
    type Error = D::Error;

    fn is_human_readable(&self) -> bool {
        self.inner.is_human_readable()
    }

    fn deserialize_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_any(DepthVisitor { inner: visitor, remaining })
    }
    fn deserialize_bool<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_bool(visitor) }
    fn deserialize_i8<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_i8(visitor) }
    fn deserialize_i16<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_i16(visitor) }
    fn deserialize_i32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_i32(visitor) }
    fn deserialize_i64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_i64(visitor) }
    fn deserialize_i128<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_i128(visitor) }
    fn deserialize_u8<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_u8(visitor) }
    fn deserialize_u16<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_u16(visitor) }
    fn deserialize_u32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_u32(visitor) }
    fn deserialize_u64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_u64(visitor) }
    fn deserialize_u128<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_u128(visitor) }
    fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_f32(visitor) }
    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_f64(visitor) }
    fn deserialize_char<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_char(visitor) }
    fn deserialize_str<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_str(visitor) }
    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_string(visitor) }
    fn deserialize_bytes<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_bytes(visitor) }
    fn deserialize_byte_buf<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_byte_buf(visitor) }
    fn deserialize_unit<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_unit(visitor) }
    fn deserialize_unit_struct<V: Visitor<'de>>(self, name: &'static str, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_unit_struct(name, visitor) }
    fn deserialize_identifier<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_identifier(visitor) }
    fn deserialize_ignored_any<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> { self.inner.deserialize_ignored_any(visitor) }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner.deserialize_option(DepthVisitor {
            inner: visitor,
            remaining: self.remaining,
        })
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.inner.deserialize_newtype_struct(
            name,
            DepthVisitor {
                inner: visitor,
                remaining: self.remaining,
            },
        )
    }

    fn deserialize_seq<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_seq(DepthVisitor { inner: visitor, remaining })
    }

    fn deserialize_tuple<V: Visitor<'de>>(self, len: usize, visitor: V) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_tuple(len, DepthVisitor { inner: visitor, remaining })
    }

    fn deserialize_tuple_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_tuple_struct(name, len, DepthVisitor { inner: visitor, remaining })
    }

    fn deserialize_map<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_map(DepthVisitor { inner: visitor, remaining })
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        name: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_struct(name, fields, DepthVisitor { inner: visitor, remaining })
    }

    fn deserialize_enum<V: Visitor<'de>>(
        self,
        name: &'static str,
        variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        let remaining = self.enter()?;
        self.inner.deserialize_enum(name, variants, DepthVisitor { inner: visitor, remaining })
    }
}

// ============================================================================
// Bounded-Depth Binary Serializer (enforces writer/reader parity in one pass)
// ============================================================================

struct DepthLimitedSerializer<S> {
    inner: S,
    remaining: usize,
}

impl<S> DepthLimitedSerializer<S> {
    #[inline]
    fn enter<E: ser::Error>(&self) -> Result<usize, E> {
        self.remaining
            .checked_sub(1)
            .ok_or_else(|| E::custom("recursion limit exceeded"))
    }
}

struct DepthWrap<'a, T: ?Sized> {
    value: &'a T,
    remaining: usize,
}

impl<T: Serialize + ?Sized> Serialize for DepthWrap<'_, T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.value.serialize(DepthLimitedSerializer {
            inner: serializer,
            remaining: self.remaining,
        })
    }
}

struct DepthCompound<C> {
    inner: C,
    remaining: usize,
}

impl<C: SerializeSeq> SerializeSeq for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_element(&DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeTuple> SerializeTuple for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_element<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_element(&DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeTupleStruct> SerializeTupleStruct for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_field(&DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeTupleVariant> SerializeTupleVariant for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_field(&DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeMap> SerializeMap for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_key<T: ?Sized + Serialize>(&mut self, key: &T) -> Result<(), Self::Error> {
        self.inner.serialize_key(&DepthWrap { value: key, remaining: self.remaining })
    }
    fn serialize_value<T: ?Sized + Serialize>(&mut self, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_value(&DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeStruct> SerializeStruct for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_field(key, &DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<C: SerializeStructVariant> SerializeStructVariant for DepthCompound<C> {
    type Ok = C::Ok;
    type Error = C::Error;
    fn serialize_field<T: ?Sized + Serialize>(&mut self, key: &'static str, value: &T) -> Result<(), Self::Error> {
        self.inner.serialize_field(key, &DepthWrap { value, remaining: self.remaining })
    }
    fn end(self) -> Result<Self::Ok, Self::Error> { self.inner.end() }
}

impl<S: Serializer> Serializer for DepthLimitedSerializer<S> {
    type Ok = S::Ok;
    type Error = S::Error;
    type SerializeSeq = DepthCompound<S::SerializeSeq>;
    type SerializeTuple = DepthCompound<S::SerializeTuple>;
    type SerializeTupleStruct = DepthCompound<S::SerializeTupleStruct>;
    type SerializeTupleVariant = DepthCompound<S::SerializeTupleVariant>;
    type SerializeMap = DepthCompound<S::SerializeMap>;
    type SerializeStruct = DepthCompound<S::SerializeStruct>;
    type SerializeStructVariant = DepthCompound<S::SerializeStructVariant>;

    fn is_human_readable(&self) -> bool { self.inner.is_human_readable() }
    fn serialize_bool(self, v: bool) -> Result<Self::Ok, Self::Error> { self.inner.serialize_bool(v) }
    fn serialize_i8(self, v: i8) -> Result<Self::Ok, Self::Error> { self.inner.serialize_i8(v) }
    fn serialize_i16(self, v: i16) -> Result<Self::Ok, Self::Error> { self.inner.serialize_i16(v) }
    fn serialize_i32(self, v: i32) -> Result<Self::Ok, Self::Error> { self.inner.serialize_i32(v) }
    fn serialize_i64(self, v: i64) -> Result<Self::Ok, Self::Error> { self.inner.serialize_i64(v) }
    fn serialize_i128(self, v: i128) -> Result<Self::Ok, Self::Error> { self.inner.serialize_i128(v) }
    fn serialize_u8(self, v: u8) -> Result<Self::Ok, Self::Error> { self.inner.serialize_u8(v) }
    fn serialize_u16(self, v: u16) -> Result<Self::Ok, Self::Error> { self.inner.serialize_u16(v) }
    fn serialize_u32(self, v: u32) -> Result<Self::Ok, Self::Error> { self.inner.serialize_u32(v) }
    fn serialize_u64(self, v: u64) -> Result<Self::Ok, Self::Error> { self.inner.serialize_u64(v) }
    fn serialize_u128(self, v: u128) -> Result<Self::Ok, Self::Error> { self.inner.serialize_u128(v) }
    fn serialize_f32(self, v: f32) -> Result<Self::Ok, Self::Error> { self.inner.serialize_f32(v) }
    fn serialize_f64(self, v: f64) -> Result<Self::Ok, Self::Error> { self.inner.serialize_f64(v) }
    fn serialize_char(self, v: char) -> Result<Self::Ok, Self::Error> { self.inner.serialize_char(v) }
    fn serialize_str(self, v: &str) -> Result<Self::Ok, Self::Error> { self.inner.serialize_str(v) }
    fn serialize_bytes(self, v: &[u8]) -> Result<Self::Ok, Self::Error> { self.inner.serialize_bytes(v) }
    fn serialize_none(self) -> Result<Self::Ok, Self::Error> { self.inner.serialize_none() }
    fn serialize_unit(self) -> Result<Self::Ok, Self::Error> { self.inner.serialize_unit() }
    fn serialize_unit_struct(self, name: &'static str) -> Result<Self::Ok, Self::Error> { self.inner.serialize_unit_struct(name) }
    fn serialize_unit_variant(self, name: &'static str, idx: u32, variant: &'static str) -> Result<Self::Ok, Self::Error> {
        let _ = self.enter()?;
        self.inner.serialize_unit_variant(name, idx, variant)
    }

    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result<Self::Ok, Self::Error> {
        self.inner.serialize_some(&DepthWrap { value, remaining: self.remaining })
    }

    fn serialize_newtype_struct<T: ?Sized + Serialize>(self, name: &'static str, value: &T) -> Result<Self::Ok, Self::Error> {
        self.inner.serialize_newtype_struct(name, &DepthWrap { value, remaining: self.remaining })
    }

    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        name: &'static str,
        idx: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<Self::Ok, Self::Error> {
        let remaining = self.enter()?;
        self.inner.serialize_newtype_variant(name, idx, variant, &DepthWrap { value, remaining })
    }

    fn serialize_seq(self, len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_seq(len)?, remaining })
    }

    fn serialize_tuple(self, len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_tuple(len)?, remaining })
    }

    fn serialize_tuple_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeTupleStruct, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_tuple_struct(name, len)?, remaining })
    }

    fn serialize_tuple_variant(
        self,
        name: &'static str,
        idx: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_tuple_variant(name, idx, variant, len)?, remaining })
    }

    fn serialize_map(self, len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_map(len)?, remaining })
    }

    fn serialize_struct(self, name: &'static str, len: usize) -> Result<Self::SerializeStruct, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_struct(name, len)?, remaining })
    }

    fn serialize_struct_variant(
        self,
        name: &'static str,
        idx: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        let remaining = self.enter()?;
        Ok(DepthCompound { inner: self.inner.serialize_struct_variant(name, idx, variant, len)?, remaining })
    }
}
