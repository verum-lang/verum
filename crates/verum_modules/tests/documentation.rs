use verum_ast::FileId;
use verum_modules::documentation::{Documentation, collect};

fn docs(source: &str) -> Documentation {
    let module = verum_fast_parser::VerumParser::new()
        .parse_module_str(source, FileId::new(17))
        .unwrap();
    collect(&module, source)
}

#[test]
fn documentation_attaches_to_actual_api_and_strips_implementation() {
    let source = "//! Статистика.\r\n/// Computes the [`Counter`].\r\n/// @param delta increment\r\n@verify(runtime)\r\npublic fn bump(delta: Int) -> Int { delta + 1 }\r\n/// The total.\r\npublic type Counter is (Int);";
    let doc = docs(source);
    assert_eq!(doc.overview, "Статистика.");
    assert!(doc.issues.is_empty(), "{doc:#?}");
    let item = &doc.items[0];
    assert_eq!(item.name, "bump");
    assert_eq!(item.kind, "function");
    assert!(item.markdown.contains("(#Counter)"), "{item:?}");
    assert!(item.signature.contains("fn bump(delta: Int) -> Int"));
    assert!(!item.signature.contains("delta +"));
    assert_eq!(item.verification_annotations.len(), 1);
    assert_eq!(item.span.file_id, FileId::new(17));
    assert_eq!(
        &source[item.span.start as usize..item.span.end as usize],
        "bump"
    );
}

#[test]
fn reports_only_true_dangling_references_and_parameter_defects() {
    let source = r#"/// Look at [`helper`] and [missing](#unknown).
/// @param stale should be amount
/// @param count value
/// @param count duplicated
/// ```verum
/// [example](#not_a_link)
/// @param example
/// ```
public fn sum(count: Int, amount: Int) -> Int { count + amount }
fn helper() {}
public const TOTAL: Int = 10;
"#;
    let doc = docs(source);
    for (code, expected) in [("DOC001", 1), ("DOC002", 2), ("DOC003", 2), ("DOC004", 1)] {
        assert_eq!(
            doc.issues.iter().filter(|d| d.code == code).count(),
            expected,
            "{doc:#?}"
        );
    }
    assert!(doc.issues.iter().all(|d| d.public));
    assert!(
        doc.issues.iter().any(|d| d.code == "DOC003"
            && source[d.span.start as usize..].starts_with("/// @param stale"))
    );
}

#[test]
fn prose_inside_a_string_or_scope_does_not_count_as_a_summary() {
    let doc = docs(
        "fn hidden() {\n  /// a local\n  let message = \"///\";\n}\n/* /// Not documentation */\npublic fn visible() {}\n",
    );
    assert_eq!(doc.issues.iter().filter(|d| d.code == "DOC001").count(), 1);
}

#[test]
fn only_explicit_syntax_examples_are_parsed_and_never_run() {
    let doc = docs(
        "/// Example.\n/// ```verum,check\n/// fn missing(\n/// ```\n/// ```verum\n/// fn sample(\n/// ```\npublic fn example() {}\n",
    );
    assert_eq!(
        doc.issues.iter().filter(|d| d.code == "DOC005").count(),
        1,
        "{doc:#?}"
    );
}

#[test]
fn documentation_links_are_utf8_ranges_and_never_resolve_by_substring() {
    let source = "//! 📚 см. [`Angle`] или [другой](#Angle).\n/// In radians.\npublic type Angle is (Float);\n";
    let d = docs(source);
    assert_eq!(d.links.len(), 2, "{d:#?}");
    for (link, expected) in d.links.iter().zip(["[`Angle`]", "[другой](#Angle)"]) {
        assert_eq!(
            &source[link.span.start as usize..link.span.end as usize],
            expected
        );
        assert_eq!(
            &source[link.target.start as usize..link.target.end as usize],
            "Angle"
        );
    }
}

#[test]
fn public_method_identity_and_ordinary_comments_are_distinct() {
    let d = docs(
        "/// Public type.\npublic type Quantity is (Int);\nimplement Quantity {\n/// Increment.\n/// @param value signed delta\npublic fn plus(&self, value: Int) -> Int { value }\n}\n/// Stale text.\n// Ordinary separator.\npublic fn no_summary() {}\n",
    );
    let method = d
        .items
        .iter()
        .find(|item| item.key == "Quantity.plus")
        .unwrap();
    assert!(method.public);
    assert!(method.markdown.starts_with("Increment."), "{d:#?}");
    assert_eq!(
        d.issues.iter().filter(|d| d.code == "DOC001").count(),
        1,
        "{d:#?}"
    );
    assert!(d.issues.iter().all(|d| d.code != "DOC004"));
}

#[test]
fn links_inside_methods_prefer_the_owner_unless_an_explicit_fragment_is_given() {
    let src = "public fn delta() {}\npublic type Quantity is (Int);\nimplement Quantity {\npublic fn delta(&self) {}\n/// [`delta`] and [global](#delta).\npublic fn sum(&self) {}\n}";
    let d = docs(src);
    assert_eq!(d.links.len(), 2, "{d:#?}");
    assert_eq!(
        d.links[0].target.start as usize,
        src.find("delta(&").unwrap()
    );
    assert_eq!(
        d.links[1].target.start as usize,
        src.find("delta()").unwrap()
    );
    assert!(
        d.items
            .iter()
            .find(|it| it.key == "Quantity.sum")
            .unwrap()
            .markdown
            .contains("#Quantity.delta")
    );
}

#[test]
fn companion_namespaces_keep_individual_members_and_parent_visibility() {
    let d = docs(
        "public type Quantity is (Int);\npublic module Quantity {\n/// Count items.\npublic fn count() -> Int { 2 }\n}\nmodule Hidden { public fn item() {} }",
    );
    assert!(
        d.items
            .iter()
            .any(|e| e.public && e.key == "Quantity.count" && e.markdown == "Count items.")
    );
    assert!(d.items.iter().any(|e| !e.public && e.key == "Hidden.item"));
    assert!(!d.issues.iter().any(|i| i.code == "DOC006"));
}

#[test]
fn preserve_type_parameters_and_implementation_constraints_without_private_fields() {
    let d = docs(
        "public type Batch<T> is { secret: T };\nimplement<T: Clone> Batch<T> {\npublic fn count(&self) -> Int { 1 }\n}",
    );
    let header = d.items.iter().find(|e| e.key == "Batch").unwrap();
    assert!(header.signature.contains("Batch<T>"), "{d:#?}");
    assert!(!header.signature.contains("secret"));
    let method = d.items.iter().find(|e| e.key == "Batch.count").unwrap();
    assert!(
        method.signature.contains("implement<T: Clone> Batch<T>"),
        "{d:#?}"
    );
    assert!(!method.signature.contains("{ 1 }"));
}

#[test]
fn collisions_are_disambiguated_without_making_bare_references_guess() {
    let d = docs(
        "public type Ticket is { public code: Int };\nimplement Ticket { public fn code(&self) -> Int { 1 } }\n/// See [`Ticket.code`].\n/// @param x\npublic fn same(x: Int) {}\npublic fn same(x: Int) {}",
    );
    assert!(
        d.items.iter().any(|e| e.key == "Ticket.code-field"),
        "{d:#?}"
    );
    assert!(d.items.iter().any(|e| e.key == "Ticket.code-method"));
    assert_eq!(
        d.issues.iter().filter(|i| i.code == "DOC006").count(),
        2,
        "{d:#?}"
    );
    assert!(d.issues.iter().any(|i| i.code == "DOC002"));
    assert!(d.issues.iter().any(|i| i.code == "DOC003"));
    assert!(d.links.is_empty());
}
