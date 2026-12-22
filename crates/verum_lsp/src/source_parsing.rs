//! Source documents use the compiler parser's script entry and original spans.
use verum_ast::{FileId, Module};
use verum_diagnostics::{Diagnostic, DiagnosticBuilder, Severity};
use verum_lexer::Lexer;
use verum_common::source_mode::SourceMode;
use verum_parser::{ParseError, ParseResult, VerumParser};

pub(crate) fn is_script(source: &str, file_id: FileId) -> bool {
    if Lexer::new(source, file_id).had_shebang() {
        return true;
    }
    let stripped = source.strip_prefix('\u{FEFF}').unwrap_or(source);
    for line in stripped.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        return trimmed == "// /// script";
    }
    false
}

pub(crate) fn parse(source: &str, file_id: FileId) -> ParseResult<Module> {
    parse_with_mode(source, file_id, SourceMode::Source)
}

pub(crate) fn parse_with_mode(source: &str, file_id: FileId, mode: SourceMode) -> ParseResult<Module> {
    let parser = VerumParser::new();
    if mode == SourceMode::Script || is_script(source, file_id) {
        parser.parse_module_script_str(source, file_id)
    } else {
        parser.parse_module_str(source, file_id)
    }
}

pub(crate) fn diagnostic(error: ParseError, source: &str) -> Diagnostic {
    // ParseError's Display consults the compiler-global source registry.
    // Editor FileIds are local to this session and text changes in memory,
    // so the only authoritative location is the range from this revision.
    let mut builder = DiagnosticBuilder::new(Severity::Error)
        .span(verum_common::span_utils::span_to_line_col_span(error.span, source, ""));
    if let Some(code) = error.code {
        builder = builder.code(code);
    }
    let mut message = error.kind.to_string();
    if let Some(help) = error.help {
        // Plain LSP clients show only the message. Also retain the help as
        // structured data for clients that support Verum diagnostics.
        message.push_str("\n  help: ");
        message.push_str(&help);
        builder = builder.help(help);
    }
    builder.message(message).build()
}
