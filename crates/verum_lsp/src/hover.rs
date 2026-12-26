//! Hover support for showing type information and documentation
//!
//! When the user hovers over a symbol, we show:
//! - Type information
//! - Refinement constraints
//! - Documentation comments
//! - Function signatures
//! - CBGR cost information (for references and functions)
//! - Attribute documentation (for @attribute syntax)

use crate::ast_format::{
    format_context_requirement, format_expr, format_function_signature, format_protocol_decl,
    format_type, format_type_decl, get_builtin_info,
};
use crate::cbgr_hints::CbgrHintProvider;
use crate::document::{CbgrCostInfo, DocumentState, SymbolKind, extract_type_base_name};
use crate::position_utils::ast_span_to_range;
use tower_lsp::lsp_types::*;
use verum_ast::attr::{ArgSpec, ArgType, AttributeTarget};
use verum_types::attr::registry;

/// Navigation selects the identifier. The outline stores the complete
/// declaration span. Match both on the same AST node, never by containment
/// (a declaration may contain an unrelated binding of the same name).
pub(crate) fn describes_target(
    document: &DocumentState,
    symbol: &crate::document::SymbolInfo,
    target: Range,
) -> bool {
    if ast_span_to_range(&symbol.def_span, &document.text) == target {
        return true;
    }
    let Some(module) = &document.module else {
        return false;
    };
    use verum_ast::ItemKind;
    module.items.iter().any(|item| {
        let (span, name) = match (&item.kind, symbol.kind) {
            (ItemKind::Function(f), SymbolKind::Function) => (f.span, &f.name),
            (ItemKind::Type(t), SymbolKind::Type | SymbolKind::Protocol) => (t.span, &t.name),
            (ItemKind::Protocol(p), SymbolKind::Protocol) => (p.span, &p.name),
            _ => return false,
        };
        span == symbol.def_span
            && name.as_str() == symbol.name
            && ast_span_to_range(&name.span, &document.text) == target
    })
}

/// Attach comments only to the exact declaration selected by navigation.
/// Preserve receiver types, verified analysis and other contextual metadata.
pub(crate) fn documented(
    ordinary: Option<Hover>,
    docs: Option<&verum_modules::documentation::Documentation>,
    source: &str,
    target: Range,
) -> Option<Hover> {
    let entry = docs.and_then(|index| {
        let span =
            crate::position_utils::lsp_range_to_span(target, source, verum_ast::FileId::new(0))?;
        index
            .items
            .iter()
            .find(|e| e.span.start == span.start && e.span.end == span.end)
    });
    let Some(entry) = entry else { return ordinary };
    let mut hover = ordinary.unwrap_or_else(|| {
        let longest = entry
            .signature
            .as_str()
            .split(|c| c != '`')
            .map(str::len)
            .max()
            .unwrap_or(0);
        let fence = "`".repeat((longest + 1).max(3));
        Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value: format!("{fence}verum\n{}\n{fence}", entry.signature),
            }),
            range: None,
        }
    });
    let summary = entry.markdown.as_str().trim();
    if !summary.is_empty()
        && let HoverContents::Markup(markup) = &mut hover.contents
        && markup.kind == MarkupKind::Markdown
        && !markup.value.ends_with(summary)
    {
        markup.value.push_str("\n\n---\n\n");
        markup.value.push_str(summary);
    }
    Some(hover)
}

/// Generate hover information for a position in the document.
///
/// When `cbgr` is provided and the cursor is on a `&` sigil, a detailed
/// CBGR analysis (tier, escape, promotion availability) is returned instead
/// of the usual symbol hover.
pub fn hover_at_position(
    document: &DocumentState,
    cbgr: Option<&CbgrHintProvider>,
    position: Position,
) -> Option<Hover> {
    // Reference sigil? This runs first so `&panes[i]` gives CBGR info even
    // though `&` is not a word.
    if let Some(cbgr) = cbgr {
        if let Some(analysis) = cbgr.analyze_at_position(document, position) {
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: cbgr.format_hover_markdown(&analysis),
                }),
                range: Some(analysis.range),
            });
        }
    }

    // First, check if we're hovering over an attribute (after '@')
    if let Some(attr_hover) = get_attribute_hover(document, position) {
        return Some(attr_hover);
    }

    let offset = document.position_to_offset(position) as usize;

    // Check if hovering directly on a method declaration inside an `implement` block
    if let Some((func, owner, protocol, docs)) = document.find_method_at_offset(offset) {
        let mut value = format_method_hover(func, owner.as_str(), protocol.as_deref());
        let qualified = format!("{}.{}", owner, func.name.as_str());
        if let Some(sym) = document.get_symbol(&qualified)
            && let Some(ref cost) = sym.cbgr_cost
        {
            value.push_str(&format_cbgr_cost(cost));
        }
        if let Some(docs) = docs {
            value.push_str("\n---\n");
            value.push_str(&docs);
        }
        return Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: Some(ast_span_to_range(&func.name.span, &document.text)),
        });
    }

    // Get the word at the position
    if let Some(word) = document.word_at_position(position) {
        // Check if hovering on a member access (`receiver.member`)
        if let Some(member_hover) = get_member_access_hover(document, position, offset, &word) {
            return Some(member_hover);
        }

        // Check scoped local bindings and parameters (with resolved inferred types)
        if let Some(binding) = find_local_binding_at(document, &word, offset) {
            let mut value = format!("```verum\nlet {}: {}\n```\n", word, binding.ty);
            if binding.is_param {
                value.push_str("\n*function parameter*\n");
            } else {
                value.push_str("\n*local binding*\n");
            }
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value,
                }),
                range: None,
            });
        }

        // Try to get info from the symbol table (includes CBGR cost)
        if let Some(symbol) = document.get_symbol(&word) {
            let info = format_symbol_hover(document, symbol, &word);
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: info,
                }),
                range: None,
            });
        }

        if let Some(binding) = document
            .project_bindings
            .iter()
            .find(|binding| binding.name == word.as_str())
        {
            let value = if binding.source_module.is_empty() {
                format!("```verum\n{}: {}\n```", binding.name, binding.type_display)
            } else {
                format!(
                    "```verum\n{}: {}\n```\n\n*from `{}`*",
                    binding.name, binding.type_display, binding.source_module
                )
            };
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value,
                }),
                range: None,
            });
        }

        // Try to find information about this symbol from AST
        if let Some(info) = get_symbol_info(document, &word) {
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: info,
                }),
                range: None,
            });
        }

        // Check if it's a proof keyword or tactic
        if let Some(info) = get_proof_keyword_hover(&word) {
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: info,
                }),
                range: None,
            });
        }

        // Check if it's a reference-related keyword
        if let Some(info) = get_reference_keyword_hover(&word) {
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: info,
                }),
                range: None,
            });
        }

        // Check if it's a built-in type or keyword
        if let Some(info) = get_builtin_info(&word) {
            return Some(Hover {
                contents: HoverContents::Markup(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: info,
                }),
                range: None,
            });
        }
    }

    // Fallback: expression hover using `DocumentState::type_info` / `expr_types`
    // (only when cursor is over non-whitespace token text).
    if let Some(ch) = document.text.get(offset..).and_then(|s| s.chars().next())
        && !ch.is_whitespace()
        && let Some((span, ty)) = document.get_type_span_at_offset(offset)
    {
        let start = span.start as usize;
        let end = (span.end as usize).min(document.text.len());
        if start < end
            && document.text.is_char_boundary(start)
            && document.text.is_char_boundary(end)
        {
            let raw_expr = document.text[start..end].trim();
            if !raw_expr.is_empty() && !raw_expr.contains('\n') {
                let preview = verum_common::text_utf8::truncate_chars(raw_expr, 60);
                return Some(Hover {
                    contents: HoverContents::Markup(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: format!("```verum\n{}: {}\n```\n", preview, ty),
                    }),
                    range: Some(ast_span_to_range(&span, &document.text)),
                });
            }
        }
    }

    None
}

/// Find the innermost lexical `LocalBinding` matching `name` at `offset`.
fn find_local_binding_at<'a>(
    document: &'a DocumentState,
    name: &str,
    offset: usize,
) -> Option<&'a crate::document::LocalBinding> {
    let offset_u32 = u32::try_from(offset).ok()?;
    let mut best: Option<&crate::document::LocalBinding> = None;
    for binding in &document.local_bindings {
        if binding.name.as_str() != name {
            continue;
        }
        let in_scope = binding.scope_span.start <= offset_u32
            && offset_u32 <= binding.scope_span.end
            && (binding.is_param || binding.def_span.start <= offset_u32);
        if !in_scope {
            continue;
        }
        let replace = match best {
            None => true,
            Some(prev) => {
                let prev_len = prev.scope_span.end.saturating_sub(prev.scope_span.start);
                let cur_len = binding
                    .scope_span
                    .end
                    .saturating_sub(binding.scope_span.start);
                cur_len < prev_len
                    || (cur_len == prev_len && binding.def_span.start >= prev.def_span.start)
            }
        };
        if replace {
            best = Some(binding);
        }
    }
    best
}

/// Hover over a member access expression (`receiver.member`) — resolves both
/// methods (user `implement` blocks + stdlib) and record fields.
fn get_member_access_hover(
    document: &DocumentState,
    position: Position,
    offset: usize,
    member: &str,
) -> Option<Hover> {
    let (word_start, _) =
        verum_common::text_utf8::find_word_bounds(document.text.as_str(), offset, |c| {
            c.is_alphanumeric() || c == '_'
        })?;
    // Verify the character immediately before this word is `.` (not `..`).
    let before = document.text.get(..word_start)?;
    if !before.ends_with('.') || before.ends_with("..") {
        return None;
    }
    let before_dot = &before[..before.len() - 1];
    let mut recv_start = before_dot.len();
    for (idx, ch) in before_dot.char_indices().rev() {
        if ch.is_alphanumeric() || ch == '_' {
            recv_start = idx;
        } else {
            break;
        }
    }
    let receiver = &before_dot[recv_start..];
    let recv_offset = before_dot.len().saturating_sub(1);

    let owner_type = if receiver == "self" {
        document.enclosing_impl_type_at(offset)
    } else if !receiver.is_empty()
        && document
            .get_symbol(receiver)
            .is_some_and(|s| matches!(s.kind, SymbolKind::Type | SymbolKind::Protocol))
    {
        Some(verum_common::Text::from(receiver))
    } else if !receiver.is_empty()
        && let Some(ty) = document.resolve_binding_type_at(receiver, offset)
    {
        extract_type_base_name(&ty)
    } else {
        document
            .get_type_at_offset(recv_offset)
            .and_then(extract_type_base_name)
    }?;

    // 1. Check AST method declaration (gives full signature, contexts, requires/ensures, docs).
    if let Some((func, owner, protocol, docs)) =
        document.find_method_decl(Some(owner_type.as_str()), member)
    {
        let mut value = format_method_hover(func, owner.as_str(), protocol.as_deref());
        let qualified = format!("{}.{}", owner, member);
        if let Some(sym) = document.get_symbol(&qualified)
            && let Some(ref cost) = sym.cbgr_cost
        {
            value.push_str(&format_cbgr_cost(cost));
        }
        if let Some(docs) = docs {
            value.push_str("\n---\n");
            value.push_str(&docs);
        }
        let _ = position;
        return Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: None,
        });
    }

    // 2. Check TypeChecker / stdlib method table for `owner_type`.
    let methods = document.methods_for_type(owner_type.as_str());
    if let Some(method) = methods.iter().find(|m| m.name.as_str() == member) {
        let mut value = format!("```verum\n{}\n```\n", method.signature);
        if let Some(proto) = &method.protocol {
            value.push_str(&format!(
                "\n*implement `{}` for `{}`*\n",
                proto, method.owner_type
            ));
        } else {
            value.push_str(&format!("\n*method on `{}`*\n", method.owner_type));
        }
        if !method.contexts.is_empty() {
            let ctxs: Vec<&str> = method.contexts.iter().map(|c| c.as_str()).collect();
            value.push_str(&format!("\n**Contexts:** `using [{}]`\n", ctxs.join(", ")));
        }
        if !method.requires.is_empty() {
            value.push_str("\n**Preconditions:**\n");
            for req in &method.requires {
                value.push_str(&format!("- `requires {}`\n", req));
            }
        }
        if !method.ensures.is_empty() {
            value.push_str("\n**Postconditions:**\n");
            for ens in &method.ensures {
                value.push_str(&format!("- `ensures {}`\n", ens));
            }
        }
        if let Some(docs) = &method.docs {
            value.push_str("\n---\n");
            value.push_str(docs.as_str());
        }
        return Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: None,
        });
    }

    // 3. Check record field on `owner_type`.
    let qualified_field = format!("{}.{}", owner_type, member);
    if let Some(field_sym) = document.get_symbol(&qualified_field)
        && field_sym.kind == SymbolKind::Field
    {
        let ty_str = field_sym
            .ty
            .as_ref()
            .map(|t| t.to_string())
            .or_else(|| find_ast_record_field_type(document, owner_type.as_str(), member));
        let value = if let Some(ty) = ty_str {
            format!(
                "```verum\n{}.{}: {}\n```\n\n*record field on `{}`*\n",
                owner_type, member, ty, owner_type
            )
        } else {
            format!(
                "```verum\n{}.{}\n```\n\n*record field on `{}`*\n",
                owner_type, member, owner_type
            )
        };
        return Some(Hover {
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
            range: None,
        });
    }

    None
}

fn find_ast_record_field_type(
    document: &DocumentState,
    owner: &str,
    field_name: &str,
) -> Option<String> {
    let module = document.module.as_ref()?;
    for item in &module.items {
        if let verum_ast::ItemKind::Type(type_decl) = &item.kind
            && type_decl.name.as_str() == owner
            && let verum_ast::decl::TypeDeclBody::Record(fields) = &type_decl.body
        {
            for field in fields {
                if field.name.as_str() == field_name {
                    return Some(format_type(&field.ty));
                }
            }
        }
    }
    None
}

/// Format hover information for a method declared inside an `implement` block.
fn format_method_hover(
    func: &verum_ast::FunctionDecl,
    owner: &str,
    protocol: Option<&str>,
) -> String {
    let mut hover = format_function_hover(func);
    if let Some(proto) = protocol {
        hover.push_str(&format!("\n*implement `{}` for `{}`*\n", proto, owner));
    } else {
        hover.push_str(&format!("\n*method on `{}`*\n", owner));
    }
    hover
}

/// Format hover information for a symbol from the symbol table
fn format_symbol_hover(
    document: &DocumentState,
    symbol: &crate::document::SymbolInfo,
    name: &str,
) -> String {
    let mut hover = String::new();

    match symbol.kind {
        SymbolKind::Function => {
            // Get full function signature from AST
            if let Some(module) = &document.module {
                for item in module.items.iter() {
                    if let verum_ast::ItemKind::Function(func) = &item.kind
                        && func.name.as_str() == name
                        && func.span == symbol.def_span
                    {
                        hover.push_str(&format_function_hover(func));

                        // Add CBGR cost information
                        if let Some(ref cost) = symbol.cbgr_cost {
                            hover.push_str(&format_cbgr_cost(cost));
                        }

                        break;
                    }
                }
            }
        }
        SymbolKind::Type | SymbolKind::Protocol => {
            if let Some(module) = &document.module {
                for item in module.items.iter() {
                    match &item.kind {
                        verum_ast::ItemKind::Type(decl)
                            if decl.name.as_str() == name && decl.span == symbol.def_span =>
                        {
                            hover.push_str(&format_type_decl_hover(decl));
                        }
                        verum_ast::ItemKind::Protocol(decl)
                            if decl.name.as_str() == name && decl.span == symbol.def_span =>
                        {
                            hover.push_str(&format_protocol_hover(decl));
                        }
                        _ => continue,
                    }
                    break;
                }
            }
        }
        SymbolKind::Variable | SymbolKind::Parameter => {
            if let Some(ref ty) = symbol.ty {
                hover.push_str(&format!("```verum\nlet {}: {}\n```\n", name, ty));
            } else {
                hover.push_str(&format!("```verum\nlet {}\n```\n", name));
            }
            if symbol.kind == SymbolKind::Parameter {
                hover.push_str("\n*function parameter*\n");
            }
        }
        SymbolKind::Field => {
            if let Some(ref ty) = symbol.ty {
                hover.push_str(&format!("```verum\n{}: {}\n```\n", name, ty));
            } else {
                hover.push_str(&format!("```verum\n{}\n```\n", name));
            }
            hover.push_str("\n*record field*\n");
        }
        SymbolKind::Variant => {
            hover.push_str(&format!("```verum\n{}\n```\n", name));
            hover.push_str("\n*variant*\n");
        }
        SymbolKind::Module => {
            hover.push_str(&format!("```verum\nmodule {}\n```\n", name));
            hover.push_str("\n*module*\n");
        }
        SymbolKind::Constant => {
            if let Some(ref ty) = symbol.ty {
                hover.push_str(&format!("```verum\nconst {}: {}\n```\n", name, ty));
            } else {
                hover.push_str(&format!("```verum\nconst {}\n```\n", name));
            }
            hover.push_str("\n*constant*\n");
        }
    }

    // Add documentation if available
    if let Some(ref docs) = symbol.docs {
        hover.push_str("\n---\n");
        hover.push_str(docs);
    }

    hover
}

/// Format CBGR cost information for display
fn format_cbgr_cost(cost: &CbgrCostInfo) -> String {
    let mut result = String::new();
    result.push_str("\n---\n");
    result.push_str("### CBGR Cost Analysis\n\n");

    let tier_badge = match cost.tier {
        0 => "**Tier 0** (CBGR-managed)",
        1 => "**Tier 1** (statically verified)",
        2 => "**Tier 2** (unsafe)",
        _ => "Unknown tier",
    };

    result.push_str(&format!("- Reference Tier: {}\n", tier_badge));
    result.push_str(&format!(
        "- Estimated cost per dereference: ~{}ns\n",
        cost.deref_cost_ns
    ));
    result.push_str(&format!("- {}\n", cost.description));

    if cost.tier == 0 {
        result.push_str("\n> **Note**: CBGR checks the allocation generation at runtime ");
        result.push_str("to detect stale references.\n");
    } else if cost.tier == 1 {
        result.push_str("\n> **Note**: Statically verified references have zero runtime overhead ");
        result.push_str("because the compiler proves safety at compile time.\n");
    } else if cost.tier == 2 {
        result.push_str("\n> **Warning**: Unsafe references bypass all safety checks. ");
        result.push_str("Use only when you can manually guarantee memory safety.\n");
    }

    result
}

/// Get information about a symbol from the module
fn get_symbol_info(document: &DocumentState, symbol: &str) -> Option<String> {
    let module = document.module.as_ref()?;

    use verum_ast::ItemKind;

    for item in module.items.iter() {
        match &item.kind {
            ItemKind::Function(func) if func.name.as_str() == symbol => {
                return Some(format_function_hover(func));
            }
            ItemKind::Type(type_decl) if type_decl.name.as_str() == symbol => {
                return Some(format_type_decl_hover(type_decl));
            }
            ItemKind::Protocol(protocol) if protocol.name.as_str() == symbol => {
                return Some(format_protocol_hover(protocol));
            }
            _ => {}
        }
    }

    None
}

/// Format hover information for a function, including `using [...]` contexts
/// and `requires`/`ensures`/`decreases` contracts.
fn format_function_hover(func: &verum_ast::FunctionDecl) -> String {
    let mut sig = format_function_signature(func);
    for req in &func.requires {
        sig.push_str(&format!("\n    requires {}", format_expr(req)));
    }
    for ens in &func.ensures {
        sig.push_str(&format!("\n    ensures {}", format_expr(ens)));
    }
    if !func.decreases.is_empty() {
        let measures: Vec<String> = func.decreases.iter().map(format_expr).collect();
        sig.push_str(&format!("\n    decreases {}", measures.join(", ")));
    }

    let mut hover = format!("```verum\n{}\n```\n", sig);

    if !func.contexts.is_empty() {
        let ctxs: Vec<String> = func
            .contexts
            .iter()
            .map(format_context_requirement)
            .collect();
        hover.push_str(&format!("\n**Contexts:** `using [{}]`\n", ctxs.join(", ")));
    }
    if !func.requires.is_empty() {
        hover.push_str("\n**Preconditions:**\n");
        for req in &func.requires {
            hover.push_str(&format!("- `requires {}`\n", format_expr(req)));
        }
    }
    if !func.ensures.is_empty() {
        hover.push_str("\n**Postconditions:**\n");
        for ens in &func.ensures {
            hover.push_str(&format!("- `ensures {}`\n", format_expr(ens)));
        }
    }

    hover
}

/// Format hover information for a type declaration
fn format_type_decl_hover(type_decl: &verum_ast::TypeDecl) -> String {
    let formatted = format_type_decl(type_decl);
    format!("```verum\n{}\n```\n", formatted)
}

/// Format hover information for a protocol
fn format_protocol_hover(protocol: &verum_ast::ProtocolDecl) -> String {
    format!("```verum\n{}\n```\n", format_protocol_decl(protocol))
}

// =============================================================================
// ATTRIBUTE HOVER SUPPORT
// =============================================================================

/// Get hover information for an attribute at the given position
///
/// Checks if the position is on an attribute (text starting with '@')
/// and returns documentation from the AttributeRegistry.
fn get_attribute_hover(document: &DocumentState, position: Position) -> Option<Hover> {
    let line = document.get_line(position.line)?;
    let offset = position.character as usize;

    // Find if we're inside an attribute name (after '@')
    let attr_name = extract_attribute_at_position(line, offset)?;

    // Look up the attribute in the registry
    let reg = registry();
    let meta = reg.get(&attr_name)?;

    // Build the hover documentation
    let doc = format_attribute_hover(meta);

    Some(Hover {
        contents: HoverContents::Markup(MarkupContent {
            kind: MarkupKind::Markdown,
            value: doc,
        }),
        range: None,
    })
}

/// Extract attribute name if the position is within an attribute
///
/// Returns the attribute name (without '@') if the cursor is positioned
/// on an attribute like `@inline`, `@derive(...)`, etc.
fn extract_attribute_at_position(line: &str, offset: usize) -> Option<String> {
    let chars: Vec<char> = line.chars().collect();

    if offset >= chars.len() {
        return None;
    }

    // Find the '@' before our position
    let mut at_pos = None;
    for i in (0..=offset.min(chars.len() - 1)).rev() {
        if chars[i] == '@' {
            at_pos = Some(i);
            break;
        }
        // Stop if we hit something that can't be in an attribute name
        if !chars[i].is_alphanumeric() && chars[i] != '_' {
            break;
        }
    }

    let at_pos = at_pos?;

    // Extract the attribute name (identifier after '@')
    let mut name_end = at_pos + 1;
    while name_end < chars.len() && (chars[name_end].is_alphanumeric() || chars[name_end] == '_') {
        name_end += 1;
    }

    // Check if our offset is within the attribute name
    if offset < at_pos || offset > name_end {
        return None;
    }

    let name: String = chars[at_pos + 1..name_end].iter().collect();
    if name.is_empty() { None } else { Some(name) }
}

/// Format hover documentation for an attribute
fn format_attribute_hover(meta: &verum_types::attr::AttributeMetadata) -> String {
    let mut doc = String::new();

    // Header with attribute name
    doc.push_str(&format!("# @{}\n\n", meta.name.as_str()));

    // Category badge
    doc.push_str(&format!(
        "**Category:** {}\n\n",
        meta.category.display_name()
    ));

    // Main documentation
    doc.push_str(meta.doc.as_str());
    doc.push_str("\n\n");

    // Syntax section
    doc.push_str("## Syntax\n\n");
    doc.push_str("```verum\n");
    doc.push_str(&format_attribute_syntax(meta));
    doc.push_str("\n```\n\n");

    // Arguments section
    if !matches!(meta.args, ArgSpec::None) {
        doc.push_str("## Arguments\n\n");
        doc.push_str(&format_arg_spec_hover(&meta.args));
        doc.push_str("\n");
    }

    // Valid targets section
    doc.push_str("## Valid On\n\n");
    doc.push_str(&format_targets_hover(meta.targets));
    doc.push_str("\n\n");

    // Conflicts section
    if !meta.conflicts_with.is_empty() {
        doc.push_str("## Conflicts With\n\n");
        for conflict in meta.conflicts_with.iter() {
            doc.push_str(&format!("- `@{}`\n", conflict));
        }
        doc.push_str("\n");
    }

    // Requirements section
    if !meta.requires.is_empty() {
        doc.push_str("## Requires\n\n");
        for req in meta.requires.iter() {
            doc.push_str(&format!("- `@{}`\n", req));
        }
        doc.push_str("\n");
    }

    // Deprecation notice
    if let verum_common::Maybe::Some(notice) = &meta.deprecated {
        doc.push_str("---\n\n");
        doc.push_str(&format!("> **Deprecated** since {}\n", notice.since));
        if let verum_common::Maybe::Some(reason) = &notice.reason {
            doc.push_str(&format!("> \n> {}\n", reason));
        }
        if let verum_common::Maybe::Some(replacement) = &notice.replacement {
            doc.push_str(&format!("> \n> Use `@{}` instead.\n", replacement));
        }
        if let verum_common::Maybe::Some(removal) = &notice.removal {
            doc.push_str(&format!("> \n> Will be removed in {}.\n", removal));
        }
        doc.push_str("\n");
    }

    // Stability notice
    if meta.stability.requires_feature() {
        doc.push_str("---\n\n");
        doc.push_str(&format!(
            "> **{}** - This attribute may change in future versions.\n",
            meta.stability.display_name()
        ));
        if let verum_common::Maybe::Some(feature) = &meta.feature_gate {
            doc.push_str(&format!("> \n> Requires feature: `{}`\n", feature));
        }
        doc.push_str("\n");
    }

    // Extended documentation
    if let verum_common::Maybe::Some(extended) = &meta.doc_extended {
        doc.push_str("---\n\n");
        doc.push_str(extended.as_str());
        doc.push_str("\n");
    }

    doc
}

/// Format the syntax example for an attribute
fn format_attribute_syntax(meta: &verum_types::attr::AttributeMetadata) -> String {
    match &meta.args {
        ArgSpec::None => format!("@{}", meta.name),
        ArgSpec::Required(t) => format!("@{}(<{}>)", meta.name, t.description()),
        ArgSpec::Optional(t) => format!("@{}\n@{}(<{}>)", meta.name, meta.name, t.description()),
        ArgSpec::Variadic(t) => format!("@{}(<{}>...)", meta.name, t.description()),
        ArgSpec::Named(specs) => {
            let args: Vec<String> = specs
                .iter()
                .map(|s| {
                    if s.required {
                        format!("{} = <{}>", s.name, s.ty.description())
                    } else {
                        format!("{} = <{}>?", s.name, s.ty.description())
                    }
                })
                .collect();
            format!("@{}({})", meta.name, args.join(", "))
        }
        ArgSpec::Mixed { positional, named } => {
            let mut parts = Vec::new();
            if let verum_common::Maybe::Some(t) = positional {
                parts.push(format!("<{}>", t.description()));
            }
            for s in named.iter() {
                if s.required {
                    parts.push(format!("{} = <{}>", s.name, s.ty.description()));
                } else {
                    parts.push(format!("{} = <{}>?", s.name, s.ty.description()));
                }
            }
            format!("@{}({})", meta.name, parts.join(", "))
        }
        ArgSpec::Either { positional, named } => {
            let named_args: Vec<String> = named
                .iter()
                .map(|s| format!("{} = <{}>", s.name, s.ty.description()))
                .collect();
            format!(
                "@{}(<{}>)\n@{}({})",
                meta.name,
                positional.description(),
                meta.name,
                named_args.join(", ")
            )
        }
        ArgSpec::Custom { description } => format!("@{}({})", meta.name, description),
    }
}

/// Format argument specification for hover documentation
fn format_arg_spec_hover(args: &ArgSpec) -> String {
    match args {
        ArgSpec::None => String::new(),
        ArgSpec::Required(t) => format!(
            "- **Required**: {} - {}\n",
            t.description(),
            examples_for_type(t)
        ),
        ArgSpec::Optional(t) => format!(
            "- **Optional**: {} - {}\n",
            t.description(),
            examples_for_type(t)
        ),
        ArgSpec::Variadic(t) => format!(
            "- **Variadic**: One or more {} values - {}\n",
            t.description(),
            examples_for_type(t)
        ),
        ArgSpec::Named(specs) => {
            let mut s = String::new();
            for spec in specs.iter() {
                let req_str = if spec.required {
                    "(required)"
                } else {
                    "(optional)"
                };
                s.push_str(&format!(
                    "- `{}` {} - {} - {}\n",
                    spec.name,
                    req_str,
                    spec.ty.description(),
                    examples_for_type(&spec.ty)
                ));
                if let verum_common::Maybe::Some(doc) = &spec.doc {
                    s.push_str(&format!("  - {}\n", doc));
                }
                if let verum_common::Maybe::Some(default) = &spec.default {
                    s.push_str(&format!("  - Default: `{}`\n", default));
                }
            }
            s
        }
        ArgSpec::Mixed { positional, named } => {
            let mut s = String::new();
            if let verum_common::Maybe::Some(t) = positional {
                s.push_str(&format!(
                    "- **Positional** (optional): {} - {}\n",
                    t.description(),
                    examples_for_type(t)
                ));
            }
            for spec in named.iter() {
                let req_str = if spec.required {
                    "(required)"
                } else {
                    "(optional)"
                };
                s.push_str(&format!(
                    "- `{}` {} - {} - {}\n",
                    spec.name,
                    req_str,
                    spec.ty.description(),
                    examples_for_type(&spec.ty)
                ));
            }
            s
        }
        ArgSpec::Either { positional, named } => {
            let mut s = String::from("Either positional or named form:\n\n");
            s.push_str(&format!(
                "**Positional:** {} - {}\n\n",
                positional.description(),
                examples_for_type(positional)
            ));
            s.push_str("**Named:**\n");
            for spec in named.iter() {
                let req_str = if spec.required {
                    "(required)"
                } else {
                    "(optional)"
                };
                s.push_str(&format!(
                    "- `{}` {} - {}\n",
                    spec.name,
                    req_str,
                    spec.ty.description()
                ));
            }
            s
        }
        ArgSpec::Custom { description } => format!("Custom format: {}\n", description),
    }
}

/// Get example values for an argument type
fn examples_for_type(t: &ArgType) -> String {
    let examples = t.examples();
    if examples.is_empty() {
        String::new()
    } else if examples.len() == 1 {
        format!("e.g., `{}`", examples[0])
    } else {
        format!("e.g., `{}`, `{}`", examples[0], examples[1])
    }
}

/// Format valid targets for hover documentation
fn format_targets_hover(targets: AttributeTarget) -> String {
    let mut items = Vec::new();

    if targets.contains(AttributeTarget::Function) {
        items.push("- Functions (`fn`)");
    }
    if targets.contains(AttributeTarget::Type) {
        items.push("- Types (`type`)");
    }
    if targets.contains(AttributeTarget::Field) {
        items.push("- Record fields");
    }
    if targets.contains(AttributeTarget::Variant) {
        items.push("- Sum-type variants");
    }
    if targets.contains(AttributeTarget::Param) {
        items.push("- Function parameters");
    }
    if targets.contains(AttributeTarget::Module) {
        items.push("- Modules (`module`)");
    }
    if targets.contains(AttributeTarget::Protocol) {
        items.push("- Protocols (`protocol`)");
    }
    if targets.contains(AttributeTarget::Impl) {
        items.push("- Implementation blocks (`implement`)");
    }
    if targets.contains(AttributeTarget::Stmt) {
        items.push("- Statements");
    }
    if targets.contains(AttributeTarget::Expr) {
        items.push("- Expressions");
    }
    if targets.contains(AttributeTarget::MatchArm) {
        items.push("- Match arms");
    }
    if targets.contains(AttributeTarget::Loop) {
        items.push("- Loops");
    }
    if targets.contains(AttributeTarget::Static) {
        items.push("- Static values");
    }
    if targets.contains(AttributeTarget::Const) {
        items.push("- Constants");
    }

    if items.is_empty() || targets == AttributeTarget::All {
        return "All items".to_string();
    }

    items.join("\n")
}

// =============================================================================
// PROOF CONSTRUCT HOVER SUPPORT
// =============================================================================

/// Get hover information for proof keywords (theorem, lemma, tactics, etc.)
pub fn get_proof_keyword_hover(word: &str) -> Option<String> {
    match word {
        // Declaration keywords
        "theorem" => Some(
            "# `theorem`\n\n\
            Declares a theorem - a proven mathematical statement.\n\n\
            ### Syntax\n\
            ```verum\n\
            theorem name(params) -> T\n\
            requires pre_condition\n\
            ensures post_condition\n\
            proof by tactic\n\
            ```\n\n\
            ### Example\n\
            ```verum\n\
            theorem sqrt_positive(x: Float)\n\
                requires x >= 0.0\n\
                ensures result >= 0.0\n\
            proof by smt\n\
            ```"
            .to_string(),
        ),
        "lemma" => Some(
            "# `lemma`\n\n\
            Declares a lemma - a helper theorem used in proofs.\n\n\
            Lemmas are typically used to break down complex proofs into smaller, \
            reusable parts.\n\n\
            ### Syntax\n\
            ```verum\n\
            lemma name(params)\n\
                requires conditions\n\
                ensures result\n\
            proof by tactic\n\
            ```"
            .to_string(),
        ),
        "axiom" => Some(
            "# `axiom`\n\n\
            Declares an axiom - an assumed truth without proof.\n\n\
            ⚠️ **Warning**: Axioms are assumed true without verification. \
            Use sparingly and only for fundamental assumptions.\n\n\
            ### Syntax\n\
            ```verum\n\
            axiom name: Property\n\
            ```\n\n\
            ### Example\n\
            ```verum\n\
            axiom excluded_middle: forall P. P || !P\n\
            ```"
            .to_string(),
        ),
        "corollary" => Some(
            "# `corollary`\n\n\
            Declares a corollary - a result that follows directly from a theorem.\n\n\
            Corollaries are typically straightforward consequences of previously \
            proven theorems."
                .to_string(),
        ),

        // Proof structure
        "proof" => Some(
            "# `proof`\n\n\
            Begins a proof block for a theorem or lemma.\n\n\
            ### Syntax\n\
            ```verum\n\
            proof by <tactic>\n\
            // or\n\
            proof {\n\
                // proof steps\n\
            }\n\
            ```"
            .to_string(),
        ),
        "qed" => Some(
            "# `qed`\n\n\
            Marks the end of a proof (\"quod erat demonstrandum\").\n\n\
            Indicates that the proof is complete."
                .to_string(),
        ),
        "by" => Some(
            "# `by`\n\n\
            Specifies the tactic used to prove a goal.\n\n\
            ### Syntax\n\
            ```verum\n\
            proof by <tactic>\n\
            have P by <tactic>\n\
            ```"
            .to_string(),
        ),

        // Proof helpers
        "have" => Some(
            "# `have`\n\n\
            Introduces a local fact in a proof.\n\n\
            ### Syntax\n\
            ```verum\n\
            have fact: P by tactic\n\
            ```\n\n\
            The fact becomes available for subsequent proof steps."
                .to_string(),
        ),
        "show" => Some(
            "# `show`\n\n\
            Declares what the proof is trying to show.\n\n\
            ### Syntax\n\
            ```verum\n\
            show P by tactic\n\
            ```"
            .to_string(),
        ),
        "suffices" => Some(
            "# `suffices`\n\n\
            Reduces the current goal to a sufficient condition.\n\n\
            ### Syntax\n\
            ```verum\n\
            suffices P by tactic\n\
            ```\n\n\
            If `P` can be proven and `P => Goal`, then the goal is proven."
                .to_string(),
        ),
        "obtain" => Some(
            "# `obtain`\n\n\
            Destructs an existential statement to get a witness.\n\n\
            ### Syntax\n\
            ```verum\n\
            obtain x such that P from hypothesis\n\
            ```"
            .to_string(),
        ),
        "calc" => Some(
            "# `calc`\n\n\
            Begins a calculational proof chain.\n\n\
            ### Syntax\n\
            ```verum\n\
            calc {\n\
                a = b by tactic1\n\
                  = c by tactic2\n\
                  < d by tactic3\n\
            }\n\
            ```\n\n\
            Each step justifies the relation with the previous term."
                .to_string(),
        ),

        // Quantifiers
        "forall" => Some(
            "# `forall`\n\n\
            Universal quantifier - \"for all\".\n\n\
            ### Syntax\n\
            ```verum\n\
            forall x: T. P(x)\n\
            ```\n\n\
            Asserts that property P holds for all values x of type T."
                .to_string(),
        ),
        "exists" => Some(
            "# `exists`\n\n\
            Existential quantifier - \"there exists\".\n\n\
            ### Syntax\n\
            ```verum\n\
            exists x: T. P(x)\n\
            ```\n\n\
            Asserts that there is some value x of type T for which P holds."
                .to_string(),
        ),

        // Tactics
        "auto" => Some(hover_for_tactic(
            "auto",
            "Automatic proof search",
            "Attempts to discharge the goal using available hypotheses and lemmas. \
            Combines simplification, assumption matching, and basic reasoning.",
        )),
        "simp" => Some(hover_for_tactic(
            "simp",
            "Simplification",
            "Applies simplification lemmas repeatedly to rewrite the goal into a simpler form. \
            Can be configured with `simp [lemma1, lemma2]` to use specific lemmas.",
        )),
        "ring" => Some(hover_for_tactic(
            "ring",
            "Ring equation solver",
            "Proves algebraic equations in ring structures using ring axioms. \
            Works on expressions involving `+`, `-`, `*` over integers, rationals, etc.",
        )),
        "field" => Some(hover_for_tactic(
            "field",
            "Field theory solver",
            "Proves equations in field structures. Handles division and extends ring tactics.",
        )),
        "omega" => Some(hover_for_tactic(
            "omega",
            "Linear arithmetic solver",
            "Solves linear arithmetic constraints over integers. \
            Handles equations and inequalities with `+`, `-`, `*` (by constants), and comparisons.",
        )),
        "blast" => Some(hover_for_tactic(
            "blast",
            "DPLL-based proof search",
            "Aggressive automated proving using DPLL algorithm. \
            Good for propositional goals and first-order logic problems.",
        )),
        "smt" => Some(hover_for_tactic(
            "smt",
            "Automated verification engine invocation",
            "Dispatches the goal to Verum's automated verification engine. \
            Handles complex arithmetic, arrays, and quantified formulas.",
        )),
        "induction" => Some(hover_for_tactic(
            "induction",
            "Proof by induction",
            "Applies structural induction on a term. \
            Use `induction on x` to specify the induction variable.",
        )),
        "cases" => Some(hover_for_tactic(
            "cases",
            "Case analysis",
            "Splits the goal into cases based on constructors or conditions. \
            Use `cases h` to case-split on a hypothesis or value.",
        )),
        "trivial" => Some(hover_for_tactic(
            "trivial",
            "Trivial proof",
            "Solves reflexivity and simple equalities like `x == x` or `true`.",
        )),
        "assumption" => Some(hover_for_tactic(
            "assumption",
            "Proof by assumption",
            "Searches hypotheses for an exact match with the goal.",
        )),
        "contradiction" => Some(hover_for_tactic(
            "contradiction",
            "Proof by contradiction",
            "Derives `False` from contradictory hypotheses.",
        )),
        "rewrite" => Some(hover_for_tactic(
            "rewrite",
            "Rewrite using equality",
            "Replaces terms in the goal using an equality lemma. \
            Use `rewrite h` where `h: a = b` to replace `a` with `b`.",
        )),
        "apply" => Some(hover_for_tactic(
            "apply",
            "Apply lemma/theorem",
            "Matches the goal with the conclusion of a lemma and generates subgoals for premises. \
            Use `apply lemma_name` to apply a specific lemma.",
        )),
        "exact" => Some(hover_for_tactic(
            "exact",
            "Exact proof term",
            "Provides an explicit proof term that exactly matches the goal.",
        )),

        _ => None,
    }
}

/// Helper to format tactic hover information
fn hover_for_tactic(name: &str, short_desc: &str, long_desc: &str) -> String {
    format!(
        "# `{}`\n\n\
        **{}**\n\n\
        {}\n\n\
        ### Usage\n\
        ```verum\n\
        proof by {}\n\
        ```",
        name, short_desc, long_desc, name
    )
}

// =============================================================================
// REFERENCE TIER HOVER SUPPORT
// =============================================================================

/// Reference tier information for hover
pub enum RefTier {
    /// Tier 0: CBGR-managed (&T, &mut T)
    Managed,
    /// Tier 1: Compile-time verified (&checked T)
    Checked,
    /// Tier 2: Manual safety proof (&unsafe T)
    Unsafe,
}

/// Format hover information for a reference type with tier details
pub fn format_reference_type_hover(tier: RefTier, is_mut: bool, inner_type: &str) -> String {
    let (syntax, overhead, description, note) = match tier {
        RefTier::Managed => (
            if is_mut { "&mut" } else { "&" },
            "CBGR generation check per dereference",
            "**CBGR-managed reference** (Tier 0)\n\n\
            Full CBGR protection with generation tracking. \
            Memory layout: ThinRef (16 bytes) or FatRef (32 bytes).",
            "> **Note**: The runtime checks the allocation generation to detect stale references.",
        ),
        RefTier::Checked => (
            if is_mut { "&checked mut" } else { "&checked" },
            "0ns (zero overhead)",
            "**Statically verified reference** (Tier 1)\n\n\
            The compiler has proven this reference is safe through escape analysis. \
            No runtime overhead.",
            "> **Note**: Statically verified references have zero runtime overhead \
            because the compiler proves safety at compile time.",
        ),
        RefTier::Unsafe => (
            if is_mut { "&unsafe mut" } else { "&unsafe" },
            "0ns (no checks)",
            "**Unsafe reference** (Tier 2)\n\n\
            ⚠️ All safety checks are bypassed. You must manually guarantee memory safety.",
            "> **Warning**: Unsafe references bypass all safety checks. \
            Use only when you can manually guarantee memory safety.",
        ),
    };

    format!(
        "```verum\n{} {}\n```\n\n{}\n\n\
        ### Performance\n\
        - **Overhead**: {}\n\n\
        ---\n\n{}",
        syntax, inner_type, description, overhead, note
    )
}

/// Get hover for reference-related keywords
pub fn get_reference_keyword_hover(word: &str) -> Option<String> {
    match word {
        "checked" => Some(
            "# `checked`\n\n\
            Reference tier modifier for statically verified references.\n\n\
            ### Syntax\n\
            ```verum\n\
            &checked T      // immutable checked reference\n\
            &checked mut T  // mutable checked reference\n\
            ```\n\n\
            ### Properties\n\
            - **Overhead**: 0ns (compile-time verified)\n\
            - **Safety**: Compiler proves memory safety via escape analysis\n\
            - **Use case**: Hot paths where CBGR overhead is unacceptable\n\n\
            The compiler will reject `&checked` if it cannot prove safety."
                .to_string(),
        ),
        "unsafe" => Some(
            "# `unsafe`\n\n\
            Reference tier modifier for unchecked references, or code block marker.\n\n\
            ### As Reference Modifier\n\
            ```verum\n\
            &unsafe T      // unchecked immutable reference\n\
            &unsafe mut T  // unchecked mutable reference\n\
            ```\n\n\
            ⚠️ **Warning**: Bypasses all safety checks. Only use when you can \
            manually prove memory safety.\n\n\
            ### As Block Marker\n\
            ```verum\n\
            unsafe {\n\
                // code with manual safety obligations\n\
            }\n\
            ```"
            .to_string(),
        ),
        _ => None,
    }
}
