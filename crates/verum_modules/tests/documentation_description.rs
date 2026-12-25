use verum_ast::FileId;
use verum_modules::documentation::{Documentation, collect};

fn docs(source: &str) -> Documentation {
    let module = verum_fast_parser::VerumParser::new()
        .parse_module_str(source, FileId::new(23))
        .expect("valid documentation fixture");
    collect(&module, source)
}

#[test]
fn metadata_and_examples_cannot_supply_an_api_summary() {
    for comment in [
        "/// [label]: https://example.org",
        "/// <!-- private note -->",
        "/// ---",
        "///     [ignored](#missing)",
        "/// ```verum\n/// [ignored](#missing)\n/// ```",
    ] {
        let d = docs(&format!("{comment}\npublic fn phantom() {{}}"));
        assert!(!d.items[0].has_description, "{comment}: {d:#?}");
        assert_eq!(d.issues.len(), 1, "{comment}: {d:#?}");
        assert_eq!(d.issues[0].code, "DOC001");
    }
    for comment in [
        "/// **Преобразует** число.",
        "/// [Read more](https://example.org)",
        "/// ```verum\n/// fn sample() {}\n/// ```\n/// A real summary.",
    ] {
        let d = docs(&format!("{comment}\npublic fn described() {{}}"));
        assert!(d.items[0].has_description, "{comment}: {d:#?}");
        assert!(d.issues.is_empty(), "{comment}: {d:#?}");
    }
}

#[test]
fn parameter_tags_require_a_literal_start_of_a_paragraph_line() {
    let d = docs(
        r#"/// Does work. **@param ghost placeholder**
/// [@param x prose](https://example.org)
/// `@param y example`
/// \@param z escaped
/// &#64;param w encoded
/// > @param v quoted
public fn sample(x: Int, y: Int, z: Int, w: Int, v: Int) {}
"#,
    );
    assert_eq!(d.issues.len(), 5, "{d:#?}");
    assert!(d.issues.iter().all(|i| i.code == "DOC004"), "{d:#?}");
}

#[test]
fn tags_survive_soft_and_hard_breaks_and_inline_formatting() {
    let d = docs(
        "/// Add entries.  \n/// @param x first input\n/// @param y: **second**\n/// @param\tz `offset`\npublic fn add(x: Int, y: Int, z: Int) -> Int { x + y + z }",
    );
    assert!(d.items[0].has_description);
    assert!(d.issues.is_empty(), "{d:#?}");

    let d = docs(
        "/// @param x **number**\n/// @param y <!-- no visible description -->\npublic fn add(x: Int, y: Int) -> Int { x + y }",
    );
    assert!(!d.items[0].has_description);
    assert_eq!(d.issues.len(), 3, "{d:#?}");
    for code in ["DOC001", "DOC003", "DOC004"] {
        assert!(d.issues.iter().any(|i| i.code == code), "{d:#?}");
    }
}

#[test]
fn protocol_default_implementations_never_become_public_signatures() {
    let d = docs(
        r#"public type Readable is protocol {
    fn count(&self) -> Int { 123456 }
    fn limit(&self) -> Int = 654321;
    fn total(&self) -> Int;
};"#,
    );
    assert_eq!(d.items.len(), 4, "{d:#?}");
    for item in &d.items {
        assert!(!item.signature.contains("123456"), "{item:?}");
        assert!(!item.signature.contains("654321"), "{item:?}");
        if item.kind == "method" {
            assert!(item.signature.ends_with("-> Int"), "{item:?}");
        }
    }
}

#[test]
fn private_fields_cannot_steal_the_public_accessors_key() {
    let field = "public type Buffer is { private len: Int };";
    let accessor = "implement Buffer { public fn len(&self) -> Int { self.len } }";
    for (first, second) in [(field, accessor), (accessor, field)] {
        let d = docs(&format!(
            "{first}\n{second}\n/// Read [the size](#Buffer.len).\npublic fn inspect() {{}}"
        ));
        let method = d.items.iter().find(|e| e.key == "Buffer.len").unwrap();
        assert!(method.public && method.kind == "method");
        assert!(
            d.items
                .iter()
                .any(|e| !e.public && e.key == "Buffer.len-private-field")
        );
        assert_eq!(d.links.len(), 1, "{d:#?}");
        assert_eq!(d.links[0].target, method.span);
    }
}

#[test]
fn doc_attributes_do_not_rekey_specializations_or_hide_duplicate_methods() {
    let specialized = |attribute: &str| {
        docs(&format!(
            r#"public type Bucket<T> is {{ private item: T }};
implement Bucket<Int> {{
    @verify(runtime)
    {attribute}public fn count(&self) -> Int {{ 1 }}
}}
implement Bucket<Bool> {{
    public fn count(&self) -> Int {{ 2 }}
}}"#
        ))
    };
    let plain = specialized("");
    let updated = specialized("@doc(\"Изменённое описание {{x}}.\")\n    ");
    let count = |d: &Documentation| {
        d.items
            .iter()
            .filter(|e| e.name == "count")
            .map(|e| (e.key.clone(), e.signature.clone()))
            .collect::<verum_common::List<_>>()
    };
    let labels = count(&updated);
    assert_eq!(labels.len(), 2, "{updated:#?}");
    assert_ne!(labels[0].0, labels[1].0);
    assert_eq!(labels, count(&plain));
    let method = updated.items.iter().find(|e| e.key == labels[0].0).unwrap();
    assert!(method.markdown.contains("Изменённое описание"));
    assert!(method.signature.contains("@verify(runtime)"));
    assert!(!method.signature.contains("@doc"));
    assert_eq!(method.verification_annotations.len(), 1);

    let duplicate = docs(
        r#"public type Sample is (Int);
implement Sample {
    @doc("First.") public fn count(&self) -> Int { 1 }
    @doc("Second.") public fn count(&self) -> Int { 2 }
}"#,
    );
    assert_eq!(
        duplicate
            .issues
            .iter()
            .filter(|issue| issue.code == "DOC006")
            .count(),
        2,
        "{duplicate:#?}"
    );
}
