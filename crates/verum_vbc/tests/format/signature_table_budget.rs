//! Exercise both sides of the cumulative limit without allocating a GiB.
use super::*;
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_fast_parser::Parser;

#[test]
fn each_back_reference_consumes_the_full_checked_declaration_budget() {
    let mut ast = Parser::new("fn retain(value: Int) -> Int { value }")
        .parse_module()
        .unwrap();
    let ItemKind::Function(function) = ast.items.remove(0).kind else {
        panic!("expected a function")
    };
    let signature = capture_source_signature(&function, false).unwrap();
    let bytes = super::super::encode(&signature, false).unwrap().len();
    let used = MAX_EXPANDED_BYTES - 2 * bytes;
    let mut writer = Writer {
        budget: Budget(used),
        ..Writer::default()
    };
    let mut wire = vec![];
    for _ in 0..2 {
        writer.write(&mut wire, Some(&signature), false, 1).unwrap();
    }
    assert_eq!(writer.budget.0, MAX_EXPANDED_BYTES);
    assert!(
        matches!(writer.write(&mut wire, Some(&signature), false, 1),
        Err(VbcError::Serialization(e)) if e == BUDGET)
    );
    let mut reader = Reader {
        budget: Budget(used),
        ..Reader::default()
    };
    let mut pos = 0;
    let first = reader
        .read(&wire, &mut pos, false, 1)
        .unwrap()
        .unwrap();
    let ref_start = pos;
    let second = reader
        .read(&wire, &mut pos, false, 1)
        .unwrap()
        .unwrap();
    assert!(Arc::ptr_eq(&first, &second));
    assert_eq!(reader.budget.0, MAX_EXPANDED_BYTES);
    assert_eq!(pos, wire.len());
    let reference = &wire[ref_start..];
    assert!(
        matches!(reader.read(reference, &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == BUDGET)
    );
    assert!(
        matches!(reader.read(reference, &mut 0, false, 0),
        Err(VbcError::Deserialization(e)) if e == ARITY)
    );
    assert!(
        matches!(reader.read(&reference[..reference.len() - 1], &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "truncated source signature identity")
    );
    assert!(
        matches!(Reader::default().read(reference, &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "undefined source signature index")
    );
    assert!(
        matches!(Reader::default().read(&wire[..ref_start - 1], &mut 0, false, 1),
        Err(VbcError::Deserialization(e)) if e == "truncated source signature")
    );
}
