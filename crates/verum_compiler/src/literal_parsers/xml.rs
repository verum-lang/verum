//! XML literal parser
//!
//! Tagged text literal parser: handles `tag#"content"` compile-time parsing
//! and validation. Tags are registered via @tagged_literal attribute.
//!
//! Parses and validates XML literals:
//! - xml#"<root><item>value</item></root>"

use quick_xml::{Reader, events::Event};
use verum_ast::Span;
use verum_common::{List, Text};
use verum_diagnostics::{Diagnostic, DiagnosticBuilder};

use crate::literal_registry::ParsedLiteral;

/// Parse XML literal at compile-time
///
/// Semantic literal: `xml#"<root>...</root>"` is compile-time validated XML.
/// The tagged literal syntax `tag#"content"` desugars to a meta-system call
/// that parses and validates content at compile-time, producing type XmlDocument.
///
/// # Arguments
/// - `content`: The XML string
/// - `span`: Source location for error reporting
///
/// # Returns
/// Validated XML on success
pub fn parse_xml(
    content: &Text,
    _span: Span,
    _source_file: Option<&verum_ast::SourceFile>,
) -> std::result::Result<ParsedLiteral, Diagnostic> {
    let s = content.as_str();

    if s.trim().is_empty() {
        return Err(DiagnosticBuilder::error()
            .message("XML cannot be empty")
            .build());
    }

    // Validate XML syntax using quick-xml
    let mut reader = Reader::from_str(s);
    reader.config_mut().check_end_names = true;

    // read_event borrows the UTF-8 literal. Keep the start events for the
    // EOF diagnostic without allocating a copy of every name. The reader
    // already checks the closing name and rejects unmatched end events.
    let mut open = List::new();
    loop {
        match reader.read_event() {
            Ok(Event::Eof) => break,
            Ok(Event::Start(tag)) => open.push(tag),
            Ok(Event::End(_)) => {
                open.pop();
            }
            Err(error) => {
                return Err(DiagnosticBuilder::error()
                    .message(format!(
                        "Invalid XML at byte {}: {error}",
                        reader.error_position()
                    ))
                    .build());
            }
            _ => {}
        }
    }

    if !open.is_empty() {
        let unclosed: List<_> = open.iter().map(|tag| tag.name().into_inner()).collect();
        return Err(DiagnosticBuilder::error()
            .message(format!("Unclosed XML tags: {}", unclosed.join(", ")))
            .build());
    }

    Ok(ParsedLiteral::Xml(content.clone()))
}
