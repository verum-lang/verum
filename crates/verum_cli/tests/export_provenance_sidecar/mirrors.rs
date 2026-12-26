use super::{Attribute, List, Path, declaration_header, source_frameworks};
use verum_common::FileId;
use verum_fast_parser::FastParser;

fn attributes() -> List<Attribute> {
    let module = FastParser::new()
        .parse_module_str(
            r#"@framework(mltt, "base")
@framework(lurie_htt, "HTT")
@framework(mltt, "base")
public axiom mixed() -> Bool;"#,
            FileId::new(0),
        )
        .unwrap();
    let item = &module.items[0];
    let (_, _, inner) = declaration_header(item).unwrap();
    item.attributes.iter().chain(inner).cloned().collect()
}

#[test]
fn merge_mirrors_in_source_order_and_keep_separate_occurrences() {
    let attrs = attributes();
    assert_eq!(attrs.len(), 3);
    let refs = source_frameworks(
        &attrs.as_slice()[1..],
        &attrs.as_slice()[..2],
        Path::new("sample.vr"),
        "mixed",
    )
    .unwrap();
    assert_eq!(refs.len(), 3);
    for (fw, attr) in refs.iter().zip(&attrs) {
        assert_eq!(fw.span, attr.span);
    }
    assert_eq!(refs[0].citation, refs[2].citation);
    assert_ne!(refs[0].span, refs[2].span);
}

#[test]
fn missing_or_conflicting_spans_cannot_collapse_two_markers() {
    let attrs = attributes();
    let file = Path::new("sample.vr");
    let mut duplicate = attrs[0].clone();
    duplicate.span = Default::default();
    assert!(source_frameworks(&[duplicate], &attrs, file, "mixed").is_err());
    let mut conflict = attrs[0].clone();
    conflict.span = attrs[1].span;
    assert!(source_frameworks(&[conflict], &attrs, file, "mixed").is_err());
    let repeated = [attrs[0].clone(), attrs[0].clone()];
    assert!(source_frameworks(&repeated, &[], file, "mixed").is_err());
}
