//! Source-level API ownership must agree for primitive and declared types.
use verum_ast::FileId;
use verum_modules::documentation::{Documentation, Entry, collect};

fn docs(source: &str) -> Documentation {
    let module = verum_fast_parser::VerumParser::new()
        .parse_module_str(source, FileId::new(21))
        .expect("parse member declarations");
    collect(&module, source)
}

fn member<'a>(d: &'a Documentation, key: &str) -> &'a Entry {
    let mut found = d.items.iter().filter(|item| item.key == key);
    let item = found
        .next()
        .unwrap_or_else(|| panic!("missing {key}: {d:#?}"));
    assert!(found.next().is_none(), "duplicate {key}: {d:#?}");
    item
}

#[test]
fn context_protocol_comments_belong_to_the_protocol_not_its_first_member() {
    let d = docs(
        "/// Select precision.\npublic context protocol PrecisionMode {\n    /// Query the mode.\n    fn precision() -> Int;\n}",
    );
    assert_eq!(
        member(&d, "PrecisionMode").markdown.as_str(),
        "Select precision."
    );
    assert_eq!(
        member(&d, "PrecisionMode.precision").markdown.as_str(),
        "Query the mode."
    );
    assert!(d.issues.is_empty(), "{d:#?}");
}

#[test]
fn leading_pipes_preserve_each_variants_own_comment_and_position() {
    let input = r#"/// Select a mode.
public type Mode is
    /// Round down.
    | Lower
    | Unspecified
    /// Select an exact value.
    | Exact(Int);
public fn choose() {}"#;
    let d = docs(input);
    for (name, text) in [
        ("Mode", "Select a mode."),
        ("Mode.Lower", "Round down."),
        ("Mode.Unspecified", ""),
        ("Mode.Exact", "Select an exact value."),
        ("choose", ""),
    ] {
        let entry = member(&d, name);
        assert_eq!(entry.markdown.as_str(), text);
        assert_eq!(entry.has_description, !text.is_empty());
        let identifier = name.rsplit('.').next().unwrap();
        assert_eq!(
            &input[entry.span.start as usize..entry.span.end as usize],
            identifier
        );
    }
}

#[test]
fn primitive_owners_are_public_without_redeclaring_the_builtin_type() {
    // Both atomic TypeKind variants and scalar paths occur in the real SDK.
    for owner in [
        "Int", "Float", "Bool", "Char", "Text", "Byte", "UInt32", "USize", "ISize",
    ] {
        let source = format!(
            r#"implement {owner} {{
    /// Number of slots.
    public const SLOTS: Int = 4;
    /// Read [`SLOTS`].
    public fn slots(self) -> Int {{ 4 }}
    private const SECRET: Int = 7;
    fn hidden(self) {{}}
}}
"#
        );
        let d = docs(&source);
        assert!(d.issues.is_empty(), "{owner}: {d:#?}");
        let slots = member(&d, &format!("{owner}.SLOTS"));
        assert!(slots.public);
        assert_eq!(slots.kind, "constant");
        assert_eq!(slots.markdown, "Number of slots.");
        assert!(slots.signature.contains("const SLOTS: Int = 4"));
        assert_eq!(
            &source[slots.span.start as usize..slots.span.end as usize],
            "SLOTS"
        );
        let method = member(&d, &format!("{owner}.slots"));
        assert!(method.public);
        assert_eq!(method.kind, "method");
        assert!(!method.signature.contains("{ 4 }"));
        assert_eq!(d.links.len(), 1, "{owner}: {d:#?}");
        assert_eq!(d.links[0].target, slots.span);
        for name in ["hidden", "SECRET"] {
            assert!(!member(&d, &format!("{owner}.{name}")).public);
        }
    }
}

#[test]
fn a_generic_owner_is_resolved_before_or_after_its_implementation() {
    let source = r#"implement<T> Container<T> {
    /// Type of the stored value.
    public type Element = T;
    /// Default capacity.
    public const CAPACITY: Int = 8;
    /// Count entries, up to [`CAPACITY`].
    public fn count(&self) -> Int { 0 }
    pub(cog) const LOCAL: Int = 1;
    private type Hidden = T;
}
/// Single value.
public type Container<T> is { private stored: T };
"#;
    let d = docs(source);
    assert!(d.issues.is_empty(), "{d:#?}");
    let element = member(&d, "Container.Element");
    assert_eq!(element.kind, "associated type");
    assert!(element.public);
    assert!(member(&d, "Container.count").public);
    let capacity = member(&d, "Container.CAPACITY");
    assert!(capacity.public);
    assert_eq!(d.links.len(), 1);
    assert_eq!(d.links[0].target, capacity.span);
    for key in ["Container.LOCAL", "Container.Hidden", "Container.stored"] {
        assert!(!member(&d, key).public, "{key}");
    }
}

#[test]
fn an_explicit_private_owner_dominates_member_visibility_and_primitive_spelling() {
    let source = r#"implement Secret {
    public const NUMBER: Int = 2;
    public fn reveal(&self) -> Int { 2 }
}
private type Secret is (Int);
private type UInt32 is (Int);
implement UInt32 {
    public const NUMBER: Int = 3;
    public fn reveal(&self) -> Int { 3 }
}
implement UnknownOwner {
    public fn reveal(&self) -> Int { 4 }
}
/// [Hidden](#Secret.NUMBER).
public fn visible() {}
"#;
    let d = docs(source);
    for key in [
        "Secret.NUMBER",
        "Secret.reveal",
        "UInt32.NUMBER",
        "UInt32.reveal",
        "UnknownOwner.reveal",
    ] {
        assert!(!member(&d, key).public, "{key}");
    }
    assert!(d.links.is_empty());
    assert_eq!(d.issues.len(), 1, "{d:#?}");
    assert_eq!(d.issues[0].code, "DOC002");
    assert!(d.issues[0].message.contains("private"));
}
