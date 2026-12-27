//! Compare structured VEX1 admission with actual module bytes. Require the
//! ordinary declaration schema to take the structured path on both sides.
use super::{
    BYTE_ERROR, Format, JSON_DEPTH_ERROR, MAX_DEPTH, MAX_SOURCE_SIGNATURE_BYTES, canonical_json,
    expanded_cost, size,
};
use serde::{Serialize, de::DeserializeOwned};
use verum_ast::{
    ItemKind,
    source_signature::{capture_source_signature, source_type_declaration},
};
use verum_common::{OrderedMap, Text};
use verum_fast_parser::Parser;

fn exact<T: Serialize + DeserializeOwned>(value: &T) {
    let json = serde_json::to_vec(value).unwrap();
    assert_eq!(size::measure(value).unwrap(), json.len());
    let (wire, charge) = Format::Executable.encode(value, |_| Ok(())).unwrap();
    assert_eq!(charge, json.len().max(wire.len()));
    let (decoded, cost) = Format::Executable.decode::<T>(&wire, |_| Ok(())).unwrap();
    assert_eq!(size::measure(&decoded).unwrap(), json.len());
    assert_eq!(cost, charge);
}

#[test]
fn records_and_function_headers_use_structured_accounting() {
    let ast = Parser::new(
        "type Envelope is { item: Type(1) };
         fn retain(value: Int) -> Int { value }
         context Reader { fn read() -> Int; }",
    )
    .parse_module()
    .unwrap();
    assert_eq!(ast.items.len(), 3);
    for item in &ast.items {
        match &item.kind {
            ItemKind::Type(ty) => exact(&source_type_declaration(ty).unwrap().unwrap()),
            ItemKind::Function(f) => exact(&capture_source_signature(f, false).unwrap()),
            ItemKind::Context(ctx) => {
                exact(&capture_source_signature(&ctx.methods[0], true).unwrap())
            }
            _ => panic!("unexpected declaration"),
        }
    }
}

#[test]
fn scalar_widths_escapes_and_tagged_payloads_match_the_module_formatter() {
    #[derive(Serialize, serde::Deserialize)]
    enum Tag {
        Unit,
        #[serde(rename = "na\"me\n")]
        Wrapped(Option<Text>),
        Pair(f32, f64),
        Named {
            #[serde(rename = "\\key\t")]
            data: (bool, char, ()),
        },
    }
    let mut controls = Text::new();
    for byte in 0..=127 {
        controls.push(char::from(byte));
    }
    controls.push_str("漢字🟢");
    exact(&[
        Tag::Unit,
        Tag::Wrapped(None),
        Tag::Wrapped(Some(controls)),
        Tag::Pair(-0.0, f64::MIN_POSITIVE),
        Tag::Pair(f32::MAX, f64::MAX),
        Tag::Named {
            data: (true, '"', ()),
        },
        Tag::Named {
            data: (false, '💡', ()),
        },
    ]);
    exact(&(i8::MIN, i16::MIN, i32::MIN, i64::MIN, i128::MIN));
    exact(&(u8::MAX, u16::MAX, u32::MAX, u64::MAX, u128::MAX));
    exact(&[0_u32, 9, 10, 99, 100, 999, 1000]);
    // The eight-byte binary length prefix dominates JSON quotes.
    exact(&Text::new());
}

#[test]
fn map_fallback_preserves_json_key_restrictions_and_the_byte_limit() {
    let ok = OrderedMap::from_iter([(3_u32, true)]);
    assert!(matches!(size::measure(&ok), Err(size::Error::UseFormatter)));
    assert_eq!(
        expanded_cost(&ok, 0).unwrap(),
        serde_json::to_vec(&ok).unwrap().len()
    );
    let invalid = OrderedMap::from_iter([((3, 4), true)]);
    assert!(serde_json::to_vec(&invalid).is_err());
    assert!(expanded_cost(&invalid, 0).is_err());
    let too_long = OrderedMap::from_iter([(0, "\0".repeat(MAX_SOURCE_SIGNATURE_BYTES / 6))]);
    assert!(
        expanded_cost(&too_long, 0)
            .unwrap_err()
            .contains(BYTE_ERROR)
    );
}

#[test]
fn simultaneous_limits_report_the_same_first_failure_as_the_writer() {
    struct Arrays(usize);
    impl Serialize for Arrays {
        fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
            use serde::ser::SerializeSeq;
            let mut seq = s.serialize_seq(Some(usize::from(self.0 > 1)))?;
            if self.0 > 1 {
                seq.serialize_element(&Self(self.0 - 1))?;
            }
            seq.end()
        }
    }

    // First element expands but fits on the binary wire. The outer tuple
    // opener, string quotes, comma and 126 nested openers fill the budget
    // just as the formatter is about to reject the next opener for depth.
    for (extra, reason) in [(0, JSON_DEPTH_ERROR), (1, BYTE_ERROR)] {
        let len = MAX_SOURCE_SIGNATURE_BYTES - 4 - (MAX_DEPTH - 2) + extra;
        let prefix = "\0".repeat(len / 6) + &"a".repeat(len % 6);
        let value = (prefix, Arrays(MAX_DEPTH - 1));
        let original = canonical_json(&value, None).unwrap_err();
        assert!(original.contains(reason), "{original}");
        assert_eq!(expanded_cost(&value, 0).unwrap_err(), original);
    }
}
