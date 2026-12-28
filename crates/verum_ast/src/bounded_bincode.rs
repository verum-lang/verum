//! Shared depth- and byte-bounded bincode codec for AST declaration carriers.
//!
//! Enforces explicit recursion-depth and byte-budget guards BEFORE constructing
//! AST nodes on ordinary thread stacks (never `stacker`), with deterministic
//! fixint encoding and strict trailing-byte rejection. The bounded entry points
//! admit only finite source literals, even inside nested declaration fields.

use bincode::Options;
use serde::{
    Deserialize, Deserializer, Serialize, Serializer,
    de::{
        self, DeserializeSeed, EnumAccess, MapAccess, SeqAccess, VariantAccess, Visitor,
    },
    ser::{
        self, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant,
        SerializeTuple, SerializeTupleStruct, SerializeTupleVariant,
    },
};
use std::cell::Cell;
use verum_common::{List, Text};

const NONFINITE: &str = "nonfinite source literal";

/// Canonical deterministic bincode options shared by AST binary carriers.
#[inline]
pub fn binary_options(max_bytes: usize) -> impl Options + Copy {
    bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .reject_trailing_bytes()
        .with_limit(max_bytes as u64)
}

/// Encode `value` into depth- and byte-bounded canonical bincode.
pub fn encode_bounded<T: Serialize>(
    value: &T,
    max_bytes: usize,
    max_depth: usize,
    label: &str,
) -> Result<Vec<u8>, Text> {
    let mut buf = List::new();
    encode_bounded_into(value, max_bytes, max_depth, label, &mut buf)?;
    Ok(buf.into())
}

/// Replace the contents of a reusable buffer with one canonical declaration.
/// A rejected declaration leaves no bytes available to the next record.
pub fn encode_bounded_into<T: Serialize>(
    value: &T,
    max_bytes: usize,
    max_depth: usize,
    label: &str,
    buf: &mut List<u8>,
) -> Result<(), Text> {
    // Keep oversized writes out of the reusable allocation. Finish visiting
    // the value so depth and literal errors keep their original precedence.
    struct Sink<'a> {
        bytes: &'a mut List<u8>,
        remaining: usize,
        exceeded: bool,
    }
    impl std::io::Write for Sink<'_> {
        #[inline]
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.write_all(bytes)?;
            Ok(bytes.len())
        }

        // Bincode writes even individual scalar fields with write_all. This
        // sink never produces a partial write or needs to retry one.
        #[inline]
        fn write_all(&mut self, bytes: &[u8]) -> std::io::Result<()> {
            if bytes.len() <= self.remaining {
                self.remaining -= bytes.len();
                self.bytes.extend_from_slice(bytes);
            } else {
                self.remaining = 0;
                self.exceeded = true;
            }
            Ok(())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    buf.clear();
    buf.reserve_exact(max_bytes.min(256));
    let mut sink = Sink {
        bytes: buf,
        remaining: max_bytes,
        exceeded: false,
    };
    let mut ser = bincode::Serializer::new(&mut sink, binary_options(max_bytes));
    if let Err(error) = value.serialize(DepthLimitedSerializer {
        inner: &mut ser,
        remaining: max_depth,
    }) {
        sink.bytes.clear();
        return Err(Text::from(format!("invalid {label}: {error}")));
    }
    if sink.exceeded {
        sink.bytes.clear();
        return Err(Text::from(format!("{label} exceeds its byte budget")));
    }
    Ok(())
}

/// Decode a declaration from depth- and byte-bounded canonical bincode.
///
/// Each variable-length collection element (or map entry) in the declaration
/// schema owns at least one distinct wire byte. For example, in `List<List<u8>>`
/// each outer element owns the inner length prefix, even for an empty list.
/// Each inner element owns its own byte. Tags, scalar fields and string lengths
/// likewise occupy bytes separate from their children. Thus the *sum* of the
/// counts cannot exceed the payload size. This also bounds work for zero-width
/// elements, which are outside the declaration schema.
///
/// Only wire counts consume this shared budget. Fixed tuples and struct fields
/// have schema-defined arities. Nesting depth is independent of sibling counts.
pub fn decode_bounded<T: for<'de> Deserialize<'de>>(
    payload: &[u8],
    max_bytes: usize,
    max_depth: usize,
    label: &str,
) -> Result<T, Text> {
    if payload.len() > max_bytes {
        return Err(Text::from(format!("{label} exceeds its byte budget")));
    }
    let mut cursor = Payload(payload);
    let mut de = bincode::Deserializer::with_bincode_read(&mut cursor, binary_options(max_bytes));
    let entries = Cell::new(payload.len());
    let value = T::deserialize(DepthLimitedDeserializer {
        inner: &mut de,
        remaining: ReadLimits {
            depth: max_depth,
            entries: &entries,
        },
    })
    .map_err(|error| Text::from(format!("invalid {label}: {error}")))?;
    if !cursor.0.is_empty() {
        return Err(Text::from(format!("invalid {label}: trailing bytes")));
    }
    Ok(value)
}

/// Expose the unread slice for exact framing without staging variable-length
/// fields in the I/O reader. Keep bincode's byte limit active, and reject
/// lengths larger than the remaining input *before* allocating an owned field.
struct Payload<'a>(&'a [u8]);

impl<'a> Payload<'a> {
    #[inline]
    fn field(&mut self, len: usize) -> bincode::Result<&'a [u8]> {
        let (field, rest) = self
            .0
            .split_at_checked(len)
            .ok_or(std::io::ErrorKind::UnexpectedEof)
            .map_err(std::io::Error::from)?;
        self.0 = rest;
        Ok(field)
    }
}

impl std::io::Read for Payload<'_> {
    #[inline]
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        self.0.read(buf)
    }

    #[inline]
    fn read_exact(&mut self, buf: &mut [u8]) -> std::io::Result<()> {
        self.0.read_exact(buf)
    }
}

impl<'de> bincode::BincodeRead<'de> for &mut Payload<'de> {
    #[inline]
    fn forward_read_str<V: Visitor<'de>>(&mut self, len: usize, visitor: V) -> bincode::Result<V::Value> {
        let text = std::str::from_utf8(self.field(len)?)
            .map_err(bincode::ErrorKind::InvalidUtf8Encoding)?;
        visitor.visit_borrowed_str(text)
    }

    #[inline]
    fn forward_read_bytes<V: Visitor<'de>>(&mut self, len: usize, visitor: V) -> bincode::Result<V::Value> {
        visitor.visit_borrowed_bytes(self.field(len)?)
    }

    #[inline]
    fn get_byte_buffer(&mut self, len: usize) -> bincode::Result<Vec<u8>> {
        Ok(self.field(len)?.to_vec())
    }
}

// ============================================================================
// Bounded-Depth Binary Deserializer (checks nesting BEFORE AST construction)
// ============================================================================

#[derive(Clone, Copy)]
struct ReadLimits<'a> {
    depth: usize,
    entries: &'a Cell<usize>,
}

// For bincode 1.x only these two visitors see an exact, wire-provided count.
// Check it before the collection visitor can reserve storage or iterate.
// Only a bounded, small sequence can expose a reservation hint.
struct CollectionVisitor<'a, V>(DepthVisitor<'a, V>);

impl<V> CollectionVisitor<'_, V> {
    fn charge<E: de::Error>(&self, count: Option<usize>) -> Result<(), E> {
        let entries = self.0.remaining.entries;
        let left = count
            .and_then(|n| entries.get().checked_sub(n))
            .ok_or_else(|| E::custom("collection length exceeds declaration byte budget"))?;
        entries.set(left);
        Ok(())
    }
}

impl<'de, V: Visitor<'de>> Visitor<'de> for CollectionVisitor<'_, V> {
    type Value = V::Value;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.expecting(f)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
        self.charge(seq.size_hint())?;
        self.0.visit_seq(seq)
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
        self.charge(map.size_hint())?;
        self.0.visit_map(map)
    }
}

struct DepthLimitedDeserializer<'a, D> {
    inner: D,
    remaining: ReadLimits<'a>,
}

impl<'a, D> DepthLimitedDeserializer<'a, D> {
    #[inline]
    fn enter<E: de::Error>(&self) -> Result<ReadLimits<'a>, E> {
        let depth = self
            .remaining
            .depth
            .checked_sub(1)
            .ok_or_else(|| E::custom("recursion limit exceeded"))?;
        Ok(ReadLimits {
            depth,
            ..self.remaining
        })
    }
}

struct DepthVisitor<'a, V> {
    inner: V,
    remaining: ReadLimits<'a>,
}

impl<'de, V: Visitor<'de>> Visitor<'de> for DepthVisitor<'_, V> {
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
    fn visit_f32<E: de::Error>(self, v: f32) -> Result<Self::Value, E> {
        if !v.is_finite() {
            return Err(E::custom(NONFINITE));
        }
        self.inner.visit_f32(v)
    }
    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Self::Value, E> {
        if !v.is_finite() {
            return Err(E::custom(NONFINITE));
        }
        self.inner.visit_f64(v)
    }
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

struct DepthSeed<'a, T> {
    seed: T,
    remaining: ReadLimits<'a>,
}

impl<'de, T: DeserializeSeed<'de>> DeserializeSeed<'de> for DepthSeed<'_, T> {
    type Value = T::Value;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        self.seed.deserialize(DepthLimitedDeserializer {
            inner: deserializer,
            remaining: self.remaining,
        })
    }
}

struct DepthSeqAccess<'a, A> {
    inner: A,
    remaining: ReadLimits<'a>,
}

impl<'de, A: SeqAccess<'de>> SeqAccess<'de> for DepthSeqAccess<'_, A> {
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

    // Most argument and parameter lists are short and have large elements.
    // Let them allocate exactly once, while bounding speculative reservation
    // independently of the payload size. Larger lists grow as elements arrive.
    fn size_hint(&self) -> Option<usize> {
        self.inner.size_hint().filter(|&n| n <= 4)
    }
}

struct DepthMapAccess<'a, A> {
    inner: A,
    remaining: ReadLimits<'a>,
}

impl<'de, A: MapAccess<'de>> MapAccess<'de> for DepthMapAccess<'_, A> {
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
}

struct DepthEnumAccess<'a, A> {
    inner: A,
    remaining: ReadLimits<'a>,
}

impl<'a, 'de, A: EnumAccess<'de>> EnumAccess<'de> for DepthEnumAccess<'a, A> {
    type Error = A::Error;
    type Variant = DepthVariantAccess<'a, A::Variant>;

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

struct DepthVariantAccess<'a, A> {
    inner: A,
    remaining: ReadLimits<'a>,
}

impl<'de, A: VariantAccess<'de>> VariantAccess<'de> for DepthVariantAccess<'_, A> {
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

impl<'de, D: Deserializer<'de>> Deserializer<'de> for DepthLimitedDeserializer<'_, D> {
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
    // Float leaves need validation but do not consume another nesting level.
    fn deserialize_f32<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner.deserialize_f32(DepthVisitor {
            inner: visitor,
            remaining: self.remaining,
        })
    }
    fn deserialize_f64<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.inner.deserialize_f64(DepthVisitor {
            inner: visitor,
            remaining: self.remaining,
        })
    }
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
        self.inner.deserialize_seq(CollectionVisitor(DepthVisitor {
            inner: visitor,
            remaining,
        }))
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
        self.inner.deserialize_map(CollectionVisitor(DepthVisitor {
            inner: visitor,
            remaining,
        }))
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
    fn serialize_f32(self, v: f32) -> Result<Self::Ok, Self::Error> {
        if !v.is_finite() {
            return Err(ser::Error::custom(NONFINITE));
        }
        self.inner.serialize_f32(v)
    }
    fn serialize_f64(self, v: f64) -> Result<Self::Ok, Self::Error> {
        if !v.is_finite() {
            return Err(ser::Error::custom(NONFINITE));
        }
        self.inner.serialize_f64(v)
    }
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
