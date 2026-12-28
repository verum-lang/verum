//! Wire compatibility and rejection at the declaration archive boundary.
use bincode::Options;
use verum_ast::FloatLit;
use verum_ast::bounded_bincode::{binary_options, decode_bounded, encode_bounded, encode_bounded_into};
use verum_common::{List, Maybe, Text};

#[test]
fn reads_the_exact_wire_and_rejects_every_truncated_prefix_or_suffix() {
    let declaration = (Text::from("σχήμα"), List::from_iter([1_u32, 2, 3]));
    let encoded = binary_options(128).serialize(&declaration).unwrap();
    let read =
        |payload: &[u8], max| decode_bounded::<(Text, List<u32>)>(payload, max, 16, "example");
    assert_eq!(
        encode_bounded(&declaration, 128, 16, "example").unwrap(),
        encoded
    );
    assert_eq!(read(&encoded, encoded.len()).unwrap(), declaration);
    assert!(
        read(&encoded, encoded.len() - 1)
            .unwrap_err()
            .contains("byte budget")
    );
    for n in 0..encoded.len() {
        assert!(read(&encoded[..n], encoded.len()).is_err(), "prefix {n}");
    }
    let mut trailing = encoded;
    trailing.push(0);
    assert!(
        read(&trailing, trailing.len())
            .unwrap_err()
            .contains("trailing bytes")
    );
}

#[test]
fn rejects_truncated_and_forged_text_lengths_and_invalid_utf8() {
    let decode = |bytes: &[u8]| decode_bounded::<Text>(bytes, 1024, 8, "text");
    assert!(decode(&u64::MAX.to_le_bytes()).is_err());
    assert!(decode(&1000_u64.to_le_bytes()).is_err());

    // The configured outer budget alone cannot protect a short input that
    // advertises a field larger than Vec's representable capacity. A reader
    // that reserves the declared length before checking the slice panics.
    let impossible = (isize::MAX as u64 + 1).to_le_bytes();
    assert!(decode_bounded::<Text>(&impossible, usize::MAX, 8, "text").is_err());
    let mut bytes = 1_u64.to_le_bytes().to_vec();
    bytes.push(0xff);
    assert!(decode(&bytes).is_err());
    bytes[8] = b'a';
    assert_eq!(decode(&bytes).unwrap(), "a");
}

#[test]
fn respects_exact_depth_limits_in_nested_sequences() {
    type Tree = List<List<List<u32>>>;
    let value: Tree = List::from_single(List::from_single(List::from_single(7)));
    let bytes = binary_options(128).serialize(&value).unwrap();
    assert_eq!(
        decode_bounded::<Tree>(&bytes, 128, 3, "tree").unwrap(),
        value
    );
    assert!(
        decode_bounded::<Tree>(&bytes, 128, 2, "tree")
            .unwrap_err()
            .contains("recursion limit")
    );
}

// Observe the view presented to an allocating collection, including the
// hint after it has consumed part of the input.
#[derive(Debug)]
struct Count<const MAP: bool>(usize, Option<usize>);

impl<'de, const MAP: bool> serde::Deserialize<'de> for Count<MAP> {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        if MAP {
            decoder.deserialize_map(Self(0, None))
        } else {
            decoder.deserialize_seq(Self(0, None))
        }
    }
}

impl<'de, const MAP: bool> serde::de::Visitor<'de> for Count<MAP> {
    type Value = Self;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("a collection with bounded allocation hints")
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(mut self, mut seq: A) -> Result<Self, A::Error> {
        self.1 = seq.size_hint();
        while seq.next_element::<u8>()?.is_some() {
            self.0 += 1;
            assert!(seq.size_hint().is_none_or(|n| n <= 4));
        }
        Ok(self)
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(mut self, mut map: A) -> Result<Self, A::Error> {
        assert_eq!(map.size_hint(), None);
        while map.next_entry::<u8, u8>()?.is_some() {
            self.0 += 1;
            assert_eq!(map.size_hint(), None);
        }
        Ok(self)
    }
}

#[test]
fn validates_wire_counts_before_iteration_and_bounds_allocation_hints() {
    let seq = |b: &[u8]| decode_bounded::<Count<false>>(b, usize::MAX, 1, "list");
    let map = |b: &[u8]| decode_bounded::<Count<true>>(b, usize::MAX, 1, "map");
    let mut bytes = List::from_iter(2_u64.to_le_bytes());
    bytes.extend([1, 2]);
    assert_eq!(seq(&bytes).unwrap().0, 2);
    bytes.extend([3, 4]);
    assert_eq!(map(&bytes).unwrap().0, 2);
    for n in [0_usize, 1, 2, 4, 5, 1024] {
        let mut input = List::from_iter((n as u64).to_le_bytes());
        input.extend(std::iter::repeat_n(0, n));
        let Count(count, hint) = seq(&input).unwrap();
        assert_eq!(count, n);
        assert_eq!(hint, (n <= 4).then_some(n));
    }

    let large = 131_072_u64.to_le_bytes();
    for error in [
        seq(&large).unwrap_err(),
        map(&large).unwrap_err(),
        decode_bounded::<List<()>>(&large, usize::MAX, 1, "empty").unwrap_err(),
        decode_bounded::<verum_ast::Path>(&large, usize::MAX, 8, "path").unwrap_err(),
        decode_bounded::<verum_ast::IfCondition>(&large, usize::MAX, 8, "conditions").unwrap_err(),
    ] {
        assert!(error.contains("collection length"), "{error}");
    }
    assert!(seq(&u64::MAX.to_le_bytes()).is_err());
    assert!(map(&u64::MAX.to_le_bytes()).is_err());
}

#[test]
fn collection_counts_share_a_byte_budget_but_only_nesting_consumes_depth() {
    // The two individual zero-width counts fit within the 16-byte record.
    // Charging them independently would permit disproportionate work.
    let bytes = [9_u64.to_le_bytes(), 9_u64.to_le_bytes()].concat();
    let error = decode_bounded::<(List<()>, List<()>)>(&bytes, 128, 2, "pair").unwrap_err();
    assert!(error.contains("collection length"), "{error}");

    type Rows = List<List<u8>>;
    let rows: Rows = List::from_iter([List::new(), List::from_elem(0xff, 65_537), List::new()]);
    let payload = binary_options(100_000).serialize(&rows).unwrap();
    assert_eq!(
        decode_bounded::<Rows>(&payload, payload.len(), 2, "rows").unwrap(),
        rows
    );
    let error = decode_bounded::<Rows>(&payload, payload.len(), 1, "rows").unwrap_err();
    assert!(error.contains("recursion limit"), "{error}");

    // Fixed tuple arity is not another wire count.
    type Items = List<(u8, ())>;
    let items = Items::from_elem((1, ()), 128);
    let payload = encode_bounded(&items, 136, 2, "items").unwrap();
    assert_eq!(
        decode_bounded::<Items>(&payload, 136, 2, "items").unwrap(),
        items
    );
}

fn reject_nonfinite<T: serde::Serialize + serde::de::DeserializeOwned + std::fmt::Debug>(value: T) {
    // Bypass only the bounded writer to exercise rejection of an existing wire record.
    let bytes = binary_options(128).serialize(&value).unwrap();
    for error in [
        encode_bounded(&value, 128, 16, "declaration").unwrap_err(),
        decode_bounded::<T>(&bytes, 128, 16, "declaration").unwrap_err(),
    ] {
        assert!(error.contains("invalid declaration: nonfinite"), "{error}");
    }
}

type Fields = List<Maybe<(f32, FloatLit)>>;

fn fields(x: f32, y: f64) -> Fields {
    List::from_iter([None, Some((x, FloatLit::new(y)))])
}

#[test]
fn nonfinite_scalars_and_nested_literals_fail_in_both_directions() {
    for x in [
        f32::NAN,
        f32::from_bits(0x7f80_0001),
        f32::INFINITY,
        f32::NEG_INFINITY,
    ] {
        reject_nonfinite(x);
        reject_nonfinite(fields(x, 1.25));
    }
    for y in [
        f64::NAN,
        f64::from_bits(0x7ff0_0000_0000_0001),
        f64::INFINITY,
        f64::NEG_INFINITY,
    ] {
        reject_nonfinite(y);
        reject_nonfinite(fields(1.25, y));
    }
}

#[test]
fn finite_literals_preserve_wire_bits_and_consume_no_leaf_depth() {
    for (x, y) in [
        (0.0, -0.0),
        (-0.0, 0.0),
        (f32::from_bits(1), f64::from_bits(1)),
        (f32::MIN, f64::MAX),
        (f32::MAX, f64::MIN),
    ] {
        let bytes = encode_bounded(&(x, y), 12, 1, "pair").unwrap();
        let (a, b) = decode_bounded::<(f32, f64)>(&bytes, 12, 1, "pair").unwrap();
        assert_eq!((a.to_bits(), b.to_bits()), (x.to_bits(), y.to_bits()));

        let value = fields(x, y);
        let raw = binary_options(128).serialize(&value).unwrap();
        assert_eq!(encode_bounded(&value, 128, 16, "fields").unwrap(), raw);
        let restored = decode_bounded::<Fields>(&raw, 128, 16, "fields").unwrap();
        assert_eq!(binary_options(128).serialize(&restored).unwrap(), raw);
    }
}

// The result owns no references. Its decoder can nevertheless inspect both
// variable-length fields directly in the checked input for the duration of a read.
#[derive(Debug, PartialEq)]
struct InspectedFields(usize, usize);

impl<'de> serde::Deserialize<'de> for InspectedFields {
    fn deserialize<D: serde::Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let (name, payload): (&str, &[u8]) = serde::Deserialize::deserialize(decoder)?;
        Ok(Self(name.len(), payload.len()))
    }
}

#[test]
fn borrowed_fields_require_valid_text_and_a_complete_byte_range() {
    let read = |bytes: &[u8]| decode_bounded::<InspectedFields>(bytes, 128, 4, "fields");
    let name = "λ";
    let payload = b"\xff\0\x01";
    let mut bytes = binary_options(128)
        .serialize(&(name, payload.as_slice()))
        .unwrap();
    assert_eq!(
        read(&bytes).unwrap(),
        InspectedFields(name.len(), payload.len())
    );
    let short = &bytes[..bytes.len() - 1];
    assert!(read(short).is_err());
    bytes[8] = 0xff;
    assert!(read(&bytes).is_err());
    bytes[8] = name.as_bytes()[0];
    let start = 8 + name.len();
    bytes[start..start + 8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(read(&bytes).is_err());
}

#[test]
fn reusable_output_replaces_prior_bytes_and_publishes_nothing_on_error() {
    let mut bytes = List::with_capacity(128);
    let initial = bytes.as_ptr();
    let value = (Text::from("данные"), 7_u64);
    let raw = binary_options(128).serialize(&value).unwrap();
    encode_bounded_into(&value, raw.len(), 16, "row", &mut bytes).unwrap();
    assert_eq!(bytes.as_slice(), raw.as_slice());

    let large = "x".repeat(1024);
    let error = encode_bounded_into(&large, 128, 16, "row", &mut bytes).unwrap_err();
    assert_eq!(error.as_str(), "row exceeds its byte budget");
    assert!(bytes.is_empty());
    assert_eq!(bytes.as_ptr(), initial);
    // An oversized prefix must not mask a subsequent invalid literal.
    let error = encode_bounded_into(&(large, f64::NAN), 128, 16, "row", &mut bytes).unwrap_err();
    assert!(error.contains("nonfinite"), "{error}");
    assert!(bytes.is_empty());

    let nested = (42_u8, (8_u8, 9_u8));
    assert!(encode_bounded_into(&nested, 128, 1, "row", &mut bytes).is_err());
    assert!(bytes.is_empty());
    encode_bounded_into(&42_u8, 1, 1, "row", &mut bytes).unwrap();
    assert_eq!(bytes.as_slice(), &[42]);
    assert_eq!(bytes.as_ptr(), initial);
}
