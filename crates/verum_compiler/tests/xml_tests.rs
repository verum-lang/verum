//! XML literal parser tests
//! Per AGENTS.md standards - tests in tests/ directory

use verum_ast::Span;
use verum_common::Text;
use verum_compiler::literal_parsers::parse_xml;

#[test]
fn utf8_tag_names_must_close_in_order() {
    let valid = "  <данные><項目 id='x'/><内容>é</内容></данные>  ";
    assert!(parse_xml(&Text::from(valid), Span::default(), None).is_ok());
    for malformed in [
        "<данные><項目></данные>",
        "<内容></内>",
        "<данные><項目/>",
        "</項目>",
    ] {
        assert!(
            parse_xml(&Text::from(malformed), Span::default(), None).is_err(),
            "{malformed}"
        );
    }
}

#[test]
fn test_parse_simple_xml() {
    let result = parse_xml(&Text::from("<root>content</root>"), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_with_attributes() {
    let result = parse_xml(
        &Text::from("<element id=\"123\" class=\"test\">value</element>"),
        Span::default(),
        None,
    );
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_nested() {
    let xml = "<root><parent><child>value</child></parent></root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_self_closing() {
    let result = parse_xml(&Text::from("<element />"), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_empty() {
    let result = parse_xml(&Text::from(""), Span::default(), None);
    assert!(result.is_err());
}

#[test]
fn test_parse_xml_unclosed_tag() {
    let result = parse_xml(&Text::from("<root><unclosed>"), Span::default(), None);
    assert!(result.is_err());
}

#[test]
fn test_parse_xml_mismatched_tags() {
    let result = parse_xml(&Text::from("<root></wrong>"), Span::default(), None);
    assert!(result.is_err());
}

#[test]
fn test_parse_xml_with_declaration() {
    let xml = "<?xml version=\"1.0\" encoding=\"UTF-8\"?><root>content</root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_with_namespaces() {
    let xml = "<root xmlns:ns=\"http://example.com\"><ns:element>value</ns:element></root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_cdata() {
    let xml = "<root><![CDATA[Some <special> content]]></root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_comments() {
    let xml = "<root><!-- This is a comment --><element>value</element></root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}

#[test]
fn test_parse_xml_entities() {
    let xml = "<root>&lt;escaped&gt; &amp; entities</root>";
    let result = parse_xml(&Text::from(xml), Span::default(), None);
    assert!(result.is_ok());
}
