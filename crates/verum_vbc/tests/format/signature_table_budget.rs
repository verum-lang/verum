//! Bound the expanded JSON declaration even for compact executable records.
use super::super::{Format, MAX_SOURCE_SIGNATURE_BYTES};
use super::*;
use verum_ast::{
    ItemKind, Type, TypeKind,
    bounded_bincode::encode_bounded,
    source_signature::{capture_source_signature, validate_source_signature},
};
use verum_common::{Heap, Text};
use verum_fast_parser::Parser;

fn signature() -> FunctionDecl {
    let mut ast = Parser::new("fn retain(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let ItemKind::Function(function) = ast.items.remove(0).kind else {
        panic!("expected a function")
    };
    capture_source_signature(&function, false).unwrap()
}

// Construct raw wire bytes independently of admission and its cost function.
fn binary(value: &impl serde::Serialize) -> List<u8> {
    encode_bounded(value, MAX_SOURCE_SIGNATURE_BYTES, 128, "test record")
        .unwrap()
        .into()
}

#[test]
fn each_back_reference_consumes_the_full_checked_declaration_budget() {
    let signature = signature();
    let json = serde_json::to_vec(&signature).unwrap();
    let compact = binary(&signature);
    assert!(json.len() > compact.len());
    check(&signature, Format::Module, &json, json.len());
    check(
        &signature,
        Format::Executable,
        &compact,
        compact.len().max(json.len()),
    );
}

fn check(signature: &FunctionDecl, format: Format, expected: &[u8], bytes: usize) {
    let (payload, charge) = super::super::encode(signature, false, format).unwrap();
    assert_eq!(payload.as_slice(), expected);
    assert_eq!(charge, bytes);
    let used = MAX_EXPANDED_BYTES - 2 * bytes;
    let mut writer = Writer {
        format,
        budget: Budget(used),
        ..Writer::default()
    };
    let mut wire = vec![];
    for _ in 0..2 {
        writer.write(&mut wire, Some(signature), false, 1).unwrap();
    }
    assert_eq!(writer.budget.0, MAX_EXPANDED_BYTES);
    assert!(matches!(writer.write(&mut wire, Some(signature), false, 1),
        Err(VbcError::Serialization(e)) if e == BUDGET));
    let mut reader = Reader {
        format,
        budget: Budget(used),
        ..Reader::default()
    };
    let mut pos = 0;
    let first = reader.read(&wire, &mut pos, false, 1).unwrap().unwrap();
    let ref_start = pos;
    let second = reader.read(&wire, &mut pos, false, 1).unwrap().unwrap();
    assert!(Arc::ptr_eq(&first, &second));
    assert_eq!(reader.budget.0, MAX_EXPANDED_BYTES);
    assert_eq!(pos, wire.len());
    let reference = &wire[ref_start..];
    assert!(matches!(reader.read(reference, &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == BUDGET));
    assert!(matches!(reader.read(reference, &mut 0, false, 0),
        Err(VbcError::Deserialization(e)) if e == ARITY));
    assert!(
        matches!(reader.read(&reference[..reference.len() - 1], &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "truncated source signature identity")
    );
    assert!(
        matches!(Reader::new(format).read(reference, &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "undefined source signature index")
    );
    assert!(
        matches!(Reader::new(format).read(&wire[..ref_start - 1], &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "truncated source signature")
    );
    // The compact definition alone fits. One byte less headroom must
    // reject its first reference, even when the reference is tiny.
    let mut writer = Writer::new(format);
    writer.budget = Budget(used + 1);
    let mut output = vec![];
    writer
        .write(&mut output, Some(signature), false, 1)
        .unwrap();
    assert!(
        matches!(writer.write(&mut output, Some(signature), false, 1),
        Err(VbcError::Serialization(e)) if e == BUDGET)
    );
    let mut reader = Reader::new(format);
    reader.budget = Budget(used + 1);
    let mut pos = 0;
    reader.read(&wire, &mut pos, false, 1).unwrap().unwrap();
    assert!(matches!(reader.read(&wire, &mut pos, false, 1),
        Err(VbcError::Deserialization(e)) if e == BUDGET));
}

#[test]
fn executable_signature_must_fit_the_module_json_depth() {
    let valid = signature();
    let mut signature = valid.clone();
    let mut ty = signature.return_type.take().unwrap();
    for _ in 0..43 {
        let span = ty.span;
        ty = Type::new(
            TypeKind::Reference {
                mutable: false,
                inner: Heap::new(ty),
            },
            span,
        );
    }
    signature.return_type = Some(ty);
    validate_source_signature(&signature, false).unwrap();
    let raw = binary(&signature);
    let json = serde_json::to_vec(&signature).unwrap();
    assert!(!verum_ast::source_implementation::json_nesting_depth_within(&json, 128));
    for format in [Format::Module, Format::Executable] {
        assert!(matches!(super::super::encode(&signature, false, format),
            Err(VbcError::Serialization(e)) if e.contains("JSON recursion limit")));

        let mut writer = Writer::new(format);
        let mut wire = vec![];
        writer.write(&mut wire, Some(&valid), false, 1).unwrap();
        let first = wire.clone();
        let charged = writer.budget.0;
        assert!(matches!(writer.write(&mut wire, Some(&signature), false, 1),
            Err(VbcError::Serialization(e)) if e.contains("JSON recursion limit")));
        assert!(writer.scratch.is_empty());
        assert_eq!(wire, first);
        assert_eq!(writer.budget.0, charged);
        assert_eq!(writer.entries.len(), 1);
        let allocation = writer.scratch.as_ptr();
        writer.write(&mut wire, Some(&valid), false, 1).unwrap();
        assert_eq!(writer.scratch.as_ptr(), allocation);
        assert_eq!(writer.budget.0, 2 * charged);
        assert_eq!(wire[first.len()], REFERENCE);
        let mut reader = Reader::new(format);
        let mut pos = 0;
        let first = reader.read(&wire, &mut pos, false, 1).unwrap().unwrap();
        let second = reader.read(&wire, &mut pos, false, 1).unwrap().unwrap();
        assert!(Arc::ptr_eq(&first, &second));
        assert_eq!(pos, wire.len());
    }
    assert!(
        matches!(super::super::decode(&raw, false, Format::Executable),
        Err(VbcError::Deserialization(e)) if e.contains("JSON recursion limit"))
    );
}

#[test]
fn arrays_and_tagged_objects_match_the_json_reader_boundary() {
    // A tuple variant adds one object and one array. A newtype variant
    // adds just the outer object. The enum itself is shallow in bincode.
    #[derive(serde::Serialize, serde::Deserialize)]
    enum Nested {
        Leaf,
        Wrap(Heap<Nested>),
        Pair(Heap<Nested>, bool),
    }
    for depth in [127, 128, 129] {
        let mut value = Nested::Leaf;
        for _ in 0..depth / 2 {
            value = Nested::Pair(Heap::new(value), true);
        }
        if depth % 2 == 1 {
            value = Nested::Wrap(Heap::new(value));
        }
        let json = serde_json::to_vec(&value).unwrap();
        let compact = binary(&value);
        let readable = serde_json::from_slice::<Nested>(&json).is_ok();
        assert_eq!(readable, depth == 127);
        for (format, wire) in [
            (Format::Module, json.as_slice()),
            (Format::Executable, compact.as_slice()),
        ] {
            let written = format.encode(&value, |_| Ok(()));
            let read = format.decode::<Nested>(wire, |_| Ok(()));
            if readable {
                assert_eq!(written.unwrap().0.as_slice(), wire);
                assert_eq!(serde_json::to_vec(&read.unwrap().0).unwrap(), json);
            } else {
                assert!(
                    matches!(written, Err(VbcError::Serialization(e)) if e.contains("JSON recursion limit"))
                );
                assert!(
                    matches!(read, Err(VbcError::Deserialization(e)) if e.contains("recursion limit"))
                );
            }
        }
    }
}

#[test]
fn escaped_json_bytes_are_charged_exactly_and_brackets_inside_strings_are_data() {
    let mut text = "[{".repeat(160);
    text.push_str("\\\"");
    let remaining = MAX_SOURCE_SIGNATURE_BYTES - serde_json::to_vec(&text).unwrap().len();
    text.push_str(&"\0".repeat(remaining / 6));
    text.push_str(&"a".repeat(remaining % 6));
    let value = Text::from(text);
    let json = serde_json::to_vec(&value).unwrap();
    assert_eq!(json.len(), MAX_SOURCE_SIGNATURE_BYTES);
    let compact = binary(&value);
    assert!(compact.len() < json.len());
    for (format, wire) in [
        (Format::Module, json.as_slice()),
        (Format::Executable, compact.as_slice()),
    ] {
        let (payload, bytes) = format.encode(&value, |_| Ok(())).unwrap();
        assert_eq!(bytes, json.len());
        assert_eq!(payload.as_slice(), wire);
        let (result, cost) = format.decode::<Text>(wire, |_| Ok(())).unwrap();
        assert_eq!(result, value);
        assert_eq!(cost, bytes);
    }
    let oversized = Text::from(format!("{value}a"));
    assert_eq!(
        serde_json::to_vec(&oversized).unwrap().len(),
        MAX_SOURCE_SIGNATURE_BYTES + 1
    );
    for format in [Format::Module, Format::Executable] {
        assert!(matches!(format.encode(&oversized, |_| Ok(())),
            Err(VbcError::Serialization(e)) if e.contains("byte budget")));
    }
    assert!(
        matches!(Format::Executable.decode::<Text>(&binary(&oversized), |_| Ok(())),
        Err(VbcError::Deserialization(e)) if e.contains("byte budget"))
    );
}
