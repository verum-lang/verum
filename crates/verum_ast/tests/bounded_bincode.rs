//! Wire compatibility and rejection at the declaration archive boundary.
use bincode::Options;
use verum_ast::bounded_bincode::{binary_options, decode_bounded, encode_bounded};
use verum_common::{List, Text};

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
