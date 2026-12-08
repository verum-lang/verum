//! LSP Signature Help provider for Verum.
//!
//! Locates the enclosing call expression at an LSP UTF-16 cursor position,
//! counts top-level argument commas (ignoring strings, chars, comments, and
//! nested brackets), resolves the callee across top-level functions, inline
//! modules, `implement` blocks, `protocol` declarations, and mounted project
//! bindings, and formats the signature using canonical Verum syntax.

use tower_lsp::lsp_types::*;
use verum_ast::decl::{FunctionDecl, FunctionParamKind, ImplItemKind, ProtocolItemKind};
use verum_ast::{Item, ItemKind};
use verum_common::List;

use crate::ast_format::{format_pattern, format_type};
use crate::document::DocumentState;

/// Call-site context extracted by scanning the document up to the cursor.
#[derive(Debug, Clone, PartialEq, Eq)]
struct CallContext {
    callee: String,
    active_parameter: Option<u32>,
    is_method_call: bool,
}

/// Compute LSP `SignatureHelp` for `document` at `position` (LSP UTF-16 coordinates).
pub fn signature_help(document: &DocumentState, position: Position) -> Option<SignatureHelp> {
    let call_ctx = find_call_context(document, position)?;
    let module = document.module.as_ref()?;

    let mut signatures: List<SignatureInformation> = List::new();
    let mut matched_funcs: Vec<&FunctionDecl> = Vec::new();
    let mut fallback_funcs: Vec<&FunctionDecl> = Vec::new();

    collect_matching_functions(
        &module.items,
        &call_ctx.callee,
        call_ctx.is_method_call,
        &mut matched_funcs,
        &mut fallback_funcs,
    );

    let chosen = if !matched_funcs.is_empty() {
        matched_funcs
    } else {
        fallback_funcs
    };

    for func in chosen {
        let docs = document
            .symbols
            .get(func.name.as_str())
            .and_then(|s| s.docs.as_deref());
        signatures.push(build_signature_information(
            func,
            call_ctx.is_method_call,
            call_ctx.active_parameter,
            docs,
        ));
    }

    // Fallback to imported project bindings (`mount ...`) when the callee isn't
    // declared in the current file.
    if signatures.is_empty() {
        for binding in &document.project_bindings {
            if binding.name.as_str() == call_ctx.callee
                && let Some(sig) =
                    build_binding_signature(binding.name.as_str(), binding.type_display.as_str(), call_ctx.active_parameter)
            {
                signatures.push(sig);
                break;
            }
        }
    }

    if signatures.is_empty() {
        return None;
    }

    let active_parameter = signatures
        .first()
        .and_then(|sig| sig.active_parameter);

    Some(SignatureHelp {
        signatures: signatures.into_iter().collect(),
        active_signature: Some(0),
        active_parameter,
    })
}

/// Find the enclosing function/method call and active comma index at `position`.
fn find_call_context(document: &DocumentState, position: Position) -> Option<CallContext> {
    let offset =
        verum_common::span_utils::lsp::lsp_position_to_offset(position, &document.text)?;
    let prefix = &document.text[..offset];

    if let Some((open_paren_byte, comma_count)) = find_enclosing_call_paren(prefix) {
        if let Some((callee, is_method_call)) = extract_callee_before(&prefix[..open_paren_byte]) {
            return Some(CallContext {
                callee,
                active_parameter: Some(comma_count),
                is_method_call,
            });
        }
    }

    // Fallback: cursor directly on a function identifier (e.g. manual invocation)
    let word = document.word_at_position(position)?;
    Some(CallContext {
        callee: word,
        active_parameter: None,
        is_method_call: false,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DelimKind {
    Paren,
    Bracket,
    Brace,
}

struct DelimFrame {
    kind: DelimKind,
    byte_offset: usize,
    commas: u32,
}

/// Forward scan `prefix` tracking comments, strings, char literals, and nested
/// delimiters to locate the innermost unclosed `(` and count top-level commas
/// inside it.
fn find_enclosing_call_paren(prefix: &str) -> Option<(usize, u32)> {
    let mut stack: Vec<DelimFrame> = Vec::new();
    let mut chars = prefix.char_indices().peekable();
    let mut in_line_comment = false;
    let mut block_comment_depth: u32 = 0;
    let mut in_string = false;
    let mut in_char = false;
    let mut escaped = false;

    while let Some((byte_idx, ch)) = chars.next() {
        if in_line_comment {
            if ch == '\n' {
                in_line_comment = false;
            }
            continue;
        }
        if block_comment_depth > 0 {
            if ch == '/' && matches!(chars.peek(), Some((_, '*'))) {
                chars.next();
                block_comment_depth += 1;
            } else if ch == '*' && matches!(chars.peek(), Some((_, '/'))) {
                chars.next();
                block_comment_depth -= 1;
            }
            continue;
        }
        if in_string {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
            continue;
        }
        if in_char {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '\'' {
                in_char = false;
            }
            continue;
        }

        match ch {
            '/' if matches!(chars.peek(), Some((_, '/'))) => {
                chars.next();
                in_line_comment = true;
            }
            '/' if matches!(chars.peek(), Some((_, '*'))) => {
                chars.next();
                block_comment_depth = 1;
            }
            '"' => in_string = true,
            '\'' => in_char = true,
            '(' => stack.push(DelimFrame {
                kind: DelimKind::Paren,
                byte_offset: byte_idx,
                commas: 0,
            }),
            '[' => stack.push(DelimFrame {
                kind: DelimKind::Bracket,
                byte_offset: byte_idx,
                commas: 0,
            }),
            '{' => stack.push(DelimFrame {
                kind: DelimKind::Brace,
                byte_offset: byte_idx,
                commas: 0,
            }),
            ')' => {
                if stack.last().is_some_and(|f| f.kind == DelimKind::Paren) {
                    stack.pop();
                }
            }
            ']' => {
                if stack.last().is_some_and(|f| f.kind == DelimKind::Bracket) {
                    stack.pop();
                }
            }
            '}' => {
                if stack.last().is_some_and(|f| f.kind == DelimKind::Brace) {
                    stack.pop();
                }
            }
            ',' => {
                if let Some(top) = stack.last_mut()
                    && top.kind == DelimKind::Paren
                {
                    top.commas = top.commas.saturating_add(1);
                }
            }
            _ => {}
        }
    }

    stack
        .iter()
        .rev()
        .find(|f| f.kind == DelimKind::Paren)
        .map(|f| (f.byte_offset, f.commas))
}

/// Extract the callee identifier immediately preceding `(` (skipping whitespace
/// and optional generic arguments `<...>`), plus whether it is a method call
/// preceded by `.`.
fn extract_callee_before(before_paren: &str) -> Option<(String, bool)> {
    let mut slice = before_paren.trim_end();

    // Skip optional generic arguments `foo<Int, Text>(`
    if slice.ends_with('>') {
        let mut depth = 0i32;
        let mut open_idx = None;
        for (idx, ch) in slice.char_indices().rev() {
            match ch {
                '>' => depth += 1,
                '<' => {
                    depth -= 1;
                    if depth == 0 {
                        open_idx = Some(idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        if let Some(idx) = open_idx {
            slice = slice[..idx].trim_end();
        }
    }

    // Walk backward across Unicode identifier characters
    let mut start = slice.len();
    for (byte_idx, ch) in slice.char_indices().rev() {
        if ch.is_alphanumeric() || ch == '_' {
            start = byte_idx;
        } else {
            break;
        }
    }

    let ident = &slice[start..];
    if ident.is_empty() || ident.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        return None;
    }

    // Reject control-flow keywords that take parenthesized conditions
    if matches!(ident, "if" | "while" | "for" | "match" | "return") {
        return None;
    }

    let before_ident = slice[..start].trim_end();
    let is_method_call = before_ident.ends_with('.');

    Some((ident.to_string(), is_method_call))
}

fn collect_matching_functions<'a>(
    items: &'a [Item],
    callee: &str,
    is_method_call: bool,
    preferred: &mut Vec<&'a FunctionDecl>,
    fallback: &mut Vec<&'a FunctionDecl>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Function(func) if func.name.as_str() == callee => {
                if is_method_call {
                    fallback.push(func);
                } else {
                    preferred.push(func);
                }
            }
            ItemKind::Impl(impl_decl) => {
                for impl_item in &impl_decl.items {
                    if let ImplItemKind::Function(func) = &impl_item.kind
                        && func.name.as_str() == callee
                    {
                        if is_method_call {
                            preferred.push(func);
                        } else {
                            fallback.push(func);
                        }
                    }
                }
            }
            ItemKind::Protocol(proto) => {
                for proto_item in &proto.items {
                    if let ProtocolItemKind::Function { decl, .. } = &proto_item.kind
                        && decl.name.as_str() == callee
                    {
                        if is_method_call {
                            preferred.push(decl);
                        } else {
                            fallback.push(decl);
                        }
                    }
                }
            }
            ItemKind::Module(module_decl) => {
                if let verum_common::Maybe::Some(inner_items) = &module_decl.items {
                    collect_matching_functions(
                        inner_items,
                        callee,
                        is_method_call,
                        preferred,
                        fallback,
                    );
                }
            }
            _ => {}
        }
    }
}

fn format_self_param(kind: &FunctionParamKind) -> Option<&'static str> {
    match kind {
        FunctionParamKind::SelfValue => Some("self"),
        FunctionParamKind::SelfValueMut => Some("mut self"),
        FunctionParamKind::SelfRef => Some("&self"),
        FunctionParamKind::SelfRefMut => Some("&mut self"),
        FunctionParamKind::SelfOwn => Some("%self"),
        FunctionParamKind::SelfOwnMut => Some("%mut self"),
        FunctionParamKind::SelfRefChecked => Some("&checked self"),
        FunctionParamKind::SelfRefCheckedMut => Some("&checked mut self"),
        FunctionParamKind::SelfRefUnsafe => Some("&unsafe self"),
        FunctionParamKind::SelfRefUnsafeMut => Some("&unsafe mut self"),
        FunctionParamKind::Regular { .. } => None,
    }
}

fn build_signature_information(
    func: &FunctionDecl,
    is_method_call: bool,
    active_param: Option<u32>,
    docs: Option<&str>,
) -> SignatureInformation {
    let mut label = String::new();
    if func.is_async {
        label.push_str("async ");
    }
    label.push_str("fn ");
    label.push_str(func.name.as_str());
    label.push('(');

    let mut parameters = Vec::new();
    let mut first_in_label = true;

    for param in func.params.iter() {
        let (param_str, is_receiver) = match &param.kind {
            FunctionParamKind::Regular { pattern, ty, .. } => (
                format!("{}: {}", format_pattern(pattern), format_type(ty)),
                false,
            ),
            other => (format_self_param(other).unwrap_or("self").to_string(), true),
        };

        if !first_in_label {
            label.push_str(", ");
        }
        first_in_label = false;

        let start_u16 = label.encode_utf16().count() as u32;
        label.push_str(&param_str);
        let end_u16 = label.encode_utf16().count() as u32;

        // When invoked via `receiver.method(a, b)`, `self` is already supplied
        // by the receiver, so omit it from the positional argument list.
        if !(is_method_call && is_receiver) {
            parameters.push(ParameterInformation {
                label: ParameterLabel::LabelOffsets([start_u16, end_u16]),
                documentation: None,
            });
        }
    }

    label.push(')');
    if let verum_common::Maybe::Some(ret_ty) = &func.return_type {
        label.push_str(" -> ");
        label.push_str(&format_type(ret_ty));
    }

    let bounded_active = active_param.and_then(|idx| {
        if (idx as usize) < parameters.len() {
            Some(idx)
        } else {
            None
        }
    });

    SignatureInformation {
        label,
        documentation: docs.map(|d| {
            Documentation::MarkupContent(MarkupContent {
                kind: MarkupKind::Markdown,
                value: d.to_string(),
            })
        }),
        parameters: Some(parameters),
        active_parameter: bounded_active,
    }
}

/// Build a signature from an imported project binding whose display string
/// looks like `fn(A, B) -> C`.
fn build_binding_signature(
    name: &str,
    type_display: &str,
    active_param: Option<u32>,
) -> Option<SignatureInformation> {
    let rest = type_display.trim().strip_prefix("fn(")?;
    let close = rest.find(')')?;
    let raw_params = &rest[..close];
    let ret = rest[close + 1..].trim();

    let mut label = format!("fn {name}(");
    let mut parameters = Vec::new();

    if !raw_params.trim().is_empty() {
        for (idx, param) in split_top_level_commas(raw_params).into_iter().enumerate() {
            let trimmed = param.trim();
            if idx > 0 {
                label.push_str(", ");
            }
            let start_u16 = label.encode_utf16().count() as u32;
            label.push_str(trimmed);
            let end_u16 = label.encode_utf16().count() as u32;
            parameters.push(ParameterInformation {
                label: ParameterLabel::LabelOffsets([start_u16, end_u16]),
                documentation: None,
            });
        }
    }

    label.push(')');
    if !ret.is_empty() {
        label.push(' ');
        label.push_str(ret);
    }

    let bounded_active = active_param.and_then(|idx| {
        if (idx as usize) < parameters.len() {
            Some(idx)
        } else {
            None
        }
    });

    Some(SignatureInformation {
        label,
        documentation: None,
        parameters: Some(parameters),
        active_parameter: bounded_active,
    })
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth += 1,
            ')' | ']' | '}' | '>' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(&s[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        parts.push(&s[start..]);
    }
    parts
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::FileId;

    fn utf16_slice(s: &str, range: [u32; 2]) -> String {
        let units: Vec<u16> = s.encode_utf16().collect();
        String::from_utf16(&units[range[0] as usize..range[1] as usize]).unwrap()
    }

    #[test]
    fn signature_help_inside_call_tracks_active_parameter_and_formats_verum_types() {
        let source = r#"fn compute(count: Int, items: List<Text>, target: &checked Int) -> Bool {
    true
}

fn main() {
    let ok = compute(10, ["a", "b"], );
}
"#;
        let doc = DocumentState::new(source.to_string(), 1, FileId::new(1));
        // Cursor right after the second comma on line 5: `    let ok = compute(10, ["a", "b"], |);`
        let line5 = doc.get_line(5).unwrap();
        let col_after_second_comma = line5.rfind(',').unwrap() as u32 + 2;
        let help = signature_help(&doc, Position::new(5, col_after_second_comma))
            .expect("expected signature help inside call");

        assert_eq!(help.active_signature, Some(0));
        assert_eq!(help.active_parameter, Some(2));
        let sig = &help.signatures[0];
        assert_eq!(
            sig.label,
            "fn compute(count: Int, items: List<Text>, target: &checked Int) -> Bool"
        );
        // Must NEVER contain Rust Debug AST dumps like `Path(` or `Generic {`
        assert!(!sig.label.contains("Path("));
        assert!(!sig.label.contains("Generic {"));

        let params = sig.parameters.as_ref().unwrap();
        assert_eq!(params.len(), 3);
        let ParameterLabel::LabelOffsets(r0) = params[0].label else {
            panic!("expected LabelOffsets");
        };
        let ParameterLabel::LabelOffsets(r1) = params[1].label else {
            panic!("expected LabelOffsets");
        };
        let ParameterLabel::LabelOffsets(r2) = params[2].label else {
            panic!("expected LabelOffsets");
        };
        assert_eq!(utf16_slice(&sig.label, r0), "count: Int");
        assert_eq!(utf16_slice(&sig.label, r1), "items: List<Text>");
        assert_eq!(utf16_slice(&sig.label, r2), "target: &checked Int");
    }

    #[test]
    fn signature_help_ignores_commas_in_strings_nested_calls_and_handles_utf16() {
        let source = r#"fn pair(α: Text, β: Int) -> Int { β }

fn main() {
    let λ = "→≃∀∃😀";
    let r = pair("a, b, (c)", 42);
}
"#;
        let doc = DocumentState::new(source.to_string(), 1, FileId::new(1));
        let line4 = doc.get_line(4).unwrap();
        // Cursor right before `42` (after the real comma outside the string literal)
        let pos_42 = line4.find("42").unwrap();
        let col_u16 = line4[..pos_42].encode_utf16().count() as u32;
        let help = signature_help(&doc, Position::new(4, col_u16))
            .expect("expected signature help for pair()");

        // Commas inside `"a, b, (c)"` must NOT advance the active parameter beyond index 1!
        assert_eq!(help.active_parameter, Some(1));
        let sig = &help.signatures[0];
        assert_eq!(sig.label, "fn pair(α: Text, β: Int) -> Int");

        let params = sig.parameters.as_ref().unwrap();
        let ParameterLabel::LabelOffsets(r0) = params[0].label else {
            panic!("expected LabelOffsets");
        };
        let ParameterLabel::LabelOffsets(r1) = params[1].label else {
            panic!("expected LabelOffsets");
        };
        assert_eq!(utf16_slice(&sig.label, r0), "α: Text");
        assert_eq!(utf16_slice(&sig.label, r1), "β: Int");
    }

    #[test]
    fn signature_help_resolves_method_in_implement_block_skipping_self() {
        let source = r#"type Counter is { value: Int };

implement Counter {
    fn add_scaled(&mut self, delta: Int, scale: Int) -> Int {
        self.value + delta * scale
    }
}

fn main() {
    let mut c = Counter { value: 0 };
    c.add_scaled(5, 2);
}
"#;
        let doc = DocumentState::new(source.to_string(), 1, FileId::new(1));
        let line10 = doc.get_line(10).unwrap();
        let col_after_open = line10.find('(').unwrap() as u32 + 1;
        let help = signature_help(&doc, Position::new(10, col_after_open))
            .expect("expected signature help for method call");

        assert_eq!(help.active_parameter, Some(0));
        let sig = &help.signatures[0];
        let params = sig.parameters.as_ref().unwrap();
        assert_eq!(params.len(), 2, "receiver `&mut self` skipped for method calls");
        let ParameterLabel::LabelOffsets(r0) = params[0].label else {
            panic!("expected LabelOffsets");
        };
        assert_eq!(utf16_slice(&sig.label, r0), "delta: Int");
    }

    #[test]
    fn signature_help_supports_zero_arg_functions() {
        let source = "fn init() -> Bool { true }\nfn main() { init(); }\n";
        let doc = DocumentState::new(source.to_string(), 1, FileId::new(1));
        let col = doc.get_line(1).unwrap().rfind('(').unwrap() as u32 + 1;
        let help = signature_help(&doc, Position::new(1, col))
            .expect("0-arg function should still return signature help");
        assert_eq!(help.signatures[0].label, "fn init() -> Bool");
        assert_eq!(help.signatures[0].parameters.as_ref().unwrap().len(), 0);
        assert_eq!(help.active_parameter, None);
    }
}
