//! Exact compact JSON charge for the declaration schema. Walk Serde's
//! human-readable events, not the binary lengths or an AST field list.
//! This runs after bounded binary admission and structural validation.

use super::{BYTE_ERROR, JSON_DEPTH_ERROR, MAX_DEPTH, MAX_SOURCE_SIGNATURE_BYTES};
use serde::{Serialize, ser};
use verum_common::Text;

#[derive(Debug, thiserror::Error)]
pub(super) enum Error {
    #[error("requires canonical JSON formatter")]
    UseFormatter,
    #[error("{0}")]
    Limit(&'static str),
    #[error("{0}")]
    Custom(Text),
}

impl ser::Error for Error {
    fn custom<T: std::fmt::Display>(message: T) -> Self {
        Self::Custom(message.to_string().into())
    }
}

type Result<T = ()> = std::result::Result<T, Error>;

pub(super) fn measure(value: &impl Serialize) -> Result<usize> {
    let mut size = Size { bytes: 0, depth: 0 };
    value.serialize(&mut size)?;
    Ok(size.bytes)
}

struct Size {
    bytes: usize,
    depth: usize,
}

impl Size {
    #[inline]
    fn add(&mut self, bytes: usize) -> Result {
        if bytes > MAX_SOURCE_SIGNATURE_BYTES - self.bytes {
            return Err(Error::Limit(BYTE_ERROR));
        }
        self.bytes += bytes;
        Ok(())
    }

    #[inline]
    fn quoted(&mut self, text: &str) -> Result {
        // Charge UTF-8 first, bounding both the scan and the sum below.
        self.add(text.len())?;
        let extra: usize = text
            .bytes()
            .map(|byte| match byte {
                b'"' | b'\\' | 8 | 9 | 10 | 12 | 13 => 1,
                0..=31 => 5,
                _ => 0,
            })
            .sum();
        self.add(2 + extra)
    }

    fn enter(&mut self) -> Result {
        if self.depth + 1 >= MAX_DEPTH {
            return Err(Error::Limit(JSON_DEPTH_ERROR));
        }
        self.depth += 1;
        // Match the writer's order when a record hits both limits.
        // Its closing delimiter is charged after the payload.
        self.add(1)
    }

    fn tag(&mut self, variant: &str) -> Result {
        self.enter()?;
        self.quoted(variant)?;
        self.add(1) // Colon before the variant payload.
    }

    fn container(&mut self, tag: Option<&str>) -> Result<Fields<'_>> {
        let outer = self.depth;
        if let Some(tag) = tag {
            self.tag(tag)?;
        }
        self.enter()?;
        Ok(Fields {
            size: self,
            outer,
            first: true,
        })
    }

    // Exact shortest-decimal formatting belongs to serde_json. Only the
    // scalar reaches its formatter, with a fixed bound and no allocation.
    fn float(&mut self, value: impl Serialize) -> Result {
        let mut buffer = [0; 32];
        let mut rest = &mut buffer[..];
        serde_json::to_writer(&mut rest, &value).map_err(|_| Error::UseFormatter)?;
        self.add(32 - rest.len())
    }
}

macro_rules! integers {
    ($($unsigned:ident, $u:ty, $signed:ident, $i:ty);+ $(;)?) => {$(
        fn $unsigned(self, n: $u) -> Result {
            self.add(1 + n.checked_ilog10().unwrap_or(0) as usize)
        }
        fn $signed(self, n: $i) -> Result {
            self.add(usize::from(n < 0))?;
            self.$unsigned(n.unsigned_abs())
        }
    )+};
}

impl<'a> ser::Serializer for &'a mut Size {
    type Ok = ();
    type Error = Error;
    type SerializeSeq = Fields<'a>;
    type SerializeTuple = Fields<'a>;
    type SerializeTupleStruct = Fields<'a>;
    type SerializeTupleVariant = Fields<'a>;
    type SerializeMap = ser::Impossible<(), Error>;
    type SerializeStruct = Fields<'a>;
    type SerializeStructVariant = Fields<'a>;

    integers! {
        serialize_u8, u8, serialize_i8, i8;
        serialize_u16, u16, serialize_i16, i16;
        serialize_u32, u32, serialize_i32, i32;
        serialize_u64, u64, serialize_i64, i64;
        serialize_u128, u128, serialize_i128, i128;
    }
    fn serialize_bool(self, value: bool) -> Result {
        self.add(if value { 4 } else { 5 })
    }
    fn serialize_f32(self, value: f32) -> Result {
        self.float(value)
    }
    fn serialize_f64(self, value: f64) -> Result {
        self.float(value)
    }
    fn serialize_char(self, value: char) -> Result {
        self.quoted(value.encode_utf8(&mut [0; 4]))
    }
    fn serialize_str(self, value: &str) -> Result {
        self.quoted(value)
    }
    fn serialize_bytes(self, value: &[u8]) -> Result {
        // Compact JSON emits a normal array of decimal u8 elements.
        value.serialize(self)
    }
    fn serialize_none(self) -> Result {
        self.add(4)
    }
    fn serialize_some<T: ?Sized + Serialize>(self, value: &T) -> Result {
        value.serialize(self)
    }
    fn serialize_unit(self) -> Result {
        self.add(4)
    }
    fn serialize_unit_struct(self, _: &'static str) -> Result {
        self.add(4)
    }
    fn serialize_unit_variant(self, _: &'static str, _: u32, variant: &'static str) -> Result {
        self.quoted(variant)
    }
    fn serialize_newtype_struct<T: ?Sized + Serialize>(self, _: &'static str, value: &T) -> Result {
        value.serialize(self)
    }
    fn serialize_newtype_variant<T: ?Sized + Serialize>(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        value: &T,
    ) -> Result {
        self.tag(variant)?;
        value.serialize(&mut *self)?;
        self.depth -= 1;
        self.add(1)
    }
    fn serialize_seq(self, _: Option<usize>) -> Result<Self::SerializeSeq> {
        self.container(None)
    }
    fn serialize_tuple(self, _: usize) -> Result<Self::SerializeTuple> {
        self.container(None)
    }
    fn serialize_tuple_struct(
        self,
        _: &'static str,
        _: usize,
    ) -> Result<Self::SerializeTupleStruct> {
        self.container(None)
    }
    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        _: usize,
    ) -> Result<Self::SerializeTupleVariant> {
        self.container(Some(variant))
    }
    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        variant: &'static str,
        _: usize,
    ) -> Result<Self::SerializeStructVariant> {
        self.container(Some(variant))
    }
    fn serialize_struct(self, name: &'static str, _: usize) -> Result<Self::SerializeStruct> {
        // Reserved representations such as RawValue can emit unquoted
        // fragments. The module formatter validates their own nesting.
        if name.starts_with('$') {
            return Err(Error::UseFormatter);
        }
        self.container(None)
    }
    fn serialize_map(self, _: Option<usize>) -> Result<Self::SerializeMap> {
        // Preserve serde_json's key restrictions and conversion rules.
        Err(Error::UseFormatter)
    }
    fn collect_str<T: ?Sized + std::fmt::Display>(self, _: &T) -> Result {
        Err(Error::UseFormatter)
    }
}

struct Fields<'a> {
    size: &'a mut Size,
    outer: usize,
    first: bool,
}

impl Fields<'_> {
    fn separator(&mut self) -> Result {
        self.size.add(usize::from(!self.first))?;
        self.first = false;
        Ok(())
    }
}

macro_rules! fields {
    ($trait:ident, $method:ident $(, $key:ident)?) => {
        impl ser::$trait for Fields<'_> {
            type Ok = ();
            type Error = Error;
            fn $method<T: ?Sized + Serialize>(&mut self, $($key: &'static str,)? value: &T) -> Result {
                self.separator()?;
                $(self.size.quoted($key)?;
                  self.size.add(1)?;)?
                value.serialize(&mut *self.size)
            }
            fn end(self) -> Result {
                let closing = self.size.depth - self.outer;
                self.size.depth = self.outer;
                self.size.add(closing)
            }
        }
    };
}
fields!(SerializeSeq, serialize_element);
fields!(SerializeTuple, serialize_element);
fields!(SerializeTupleStruct, serialize_field);
fields!(SerializeTupleVariant, serialize_field);
fields!(SerializeStruct, serialize_field, key);
fields!(SerializeStructVariant, serialize_field, key);
