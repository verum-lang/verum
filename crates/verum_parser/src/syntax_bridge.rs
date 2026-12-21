//! Bridge between verum_parser and verum_syntax for lossless parsing.
//!
//! This module provides:
//! - Conversion from token stream to green tree
//! - Lossless parsing that preserves all trivia
//! - Event-based parsing using verum_syntax's event infrastructure
//! - Incremental parsing support
//!
//! # Event-Based Architecture
//!
//! The event-based parsing uses the Marker/precede pattern for retroactive tree building:
//!
//! 1. Parser emits events (Start, Token, Finish, Error) via EventBuilder
//! 2. Events support forward_parent for retroactive wrapping (e.g., binary expressions)
//! 3. Events are processed by GreenTreeSink to build the green tree
//!
//! This enables:
//! - Lossless parsing (all trivia preserved)
//! - Structured error nodes for recovery
//! - Different tree representations from the same parse
//!
//! Uses the red-green tree pattern for lossless parsing infrastructure with incremental
//! re-parsing support. The bridge converts between concrete syntax tree (CST) and abstract
//! syntax tree (AST) representations while preserving all source information.

use verum_ast::{FileId, FunctionParamKind, Item, ItemKind, Module, PatternKind, Span, TypeKind};
use verum_common::{List, Shared};
use verum_lexer::lossless::{LosslessLexer, RichToken, TriviaKind as LexerTriviaKind};
use verum_lexer::{Token, TokenKind};
use verum_syntax::event::process;
use verum_syntax::{
    CompletedMarker, Event, EventBuilder, EventSink, GreenBuilder, GreenNode, GreenTreeSink,
    Marker, SyntaxKind, SyntaxNode, TextEdit, TextRange, TextSize, TokenSource, TriviaSource,
};

use crate::ParseError;
use crate::RecursiveParser;
use crate::incremental::IncrementalParserEngine;
use crate::recovery::{
    EventRecovery, Recoverable, RecoveryResult, RecoverySet, recovery_sets,
    token_kind_to_syntax_kind,
};

/// Result of lossless parsing - includes both AST and syntax tree.
#[derive(Debug)]
pub struct LosslessParse {
    /// The semantic AST (for type checking, codegen).
    pub module: Module,
    /// The lossless green tree (for formatting, refactoring).
    pub green: GreenNode,
    /// Any parse errors encountered.
    pub errors: Vec<ParseError>,
}

impl LosslessParse {
    /// Get a navigable syntax tree (red tree facade).
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    /// Reconstruct the original source (lossless).
    pub fn text(&self) -> String {
        self.green.text()
    }

    /// Check if parsing succeeded without errors.
    pub fn ok(&self) -> bool {
        self.errors.is_empty()
    }
}

/// Lossless parser that produces both AST and green tree.
pub struct LosslessParser;

impl LosslessParser {
    /// Create a new lossless parser.
    pub fn new() -> Self {
        Self
    }

    /// Parse source code losslessly using single-pass architecture.
    ///
    /// Returns both a semantic AST and a lossless green tree.
    /// Uses EventBasedParser to build green tree, then AstSink to convert to AST.
    pub fn parse(&self, source: &str, file_id: FileId) -> LosslessParse {
        // Phase 1: Use EventBasedParser to build structured green tree,
        // preserving the caller's FileId across lossless CST and diagnostics.
        let event_result = EventBasedParser::new().parse(source, file_id);

        Self::build_ast(source, file_id, event_result.green, &event_result.errors)
    }

    // The same sink and diagnostic mapping apply to fresh and edited trees.
    fn build_ast(
        source: &str,
        file_id: FileId,
        green: GreenNode,
        syntax_errors: &[verum_syntax::ParseError],
    ) -> LosslessParse {
        let syntax = SyntaxNode::new_root(green.clone());
        let ast_result = crate::ast_sink::syntax_to_ast(source, &syntax, file_id);

        // Combine errors from both phases
        let mut errors: Vec<ParseError> = Vec::new();
        for syntax_err in syntax_errors {
            errors.push(ParseError::invalid_syntax(
                syntax_err.message.clone(),
                Span::new(syntax_err.range.start(), syntax_err.range.end(), file_id),
            ));
        }
        for err in ast_result.errors {
            errors.push(err);
        }

        LosslessParse {
            module: ast_result.module,
            green,
            errors,
        }
    }
}

impl Default for LosslessParser {
    fn default() -> Self {
        Self::new()
    }
}

/// Incremental parser for IDE use cases.
///
/// Shares the same grammar-aware subtree replacement as LSP documents.
pub struct IncrementalParser {
    engine: IncrementalParserEngine,
    version: u64,
    file_id: FileId,
}

impl IncrementalParser {
    /// Create a new incremental parser.
    pub fn new() -> Self {
        Self::with_file_id(FileId::new(0))
    }

    /// Create an incremental parser with a specific file ID.
    pub fn with_file_id(file_id: FileId) -> Self {
        Self {
            engine: IncrementalParserEngine::new(),
            version: 0,
            file_id,
        }
    }

    /// Parse the source, reusing the old file's unchanged nodes where possible.
    pub fn parse(&mut self, source: &str, file_id: FileId) -> LosslessParse {
        let green = if let Some(cached) = self.engine.tree()
            && self.file_id == file_id
        {
            if self.engine.source() == source {
                cached.clone()
            } else {
                self.engine.apply_edit(self.compute_single_edit(source))
            }
        } else {
            self.engine.parse_full(source)
        };
        self.file_id = file_id;
        LosslessParser::build_ast(source, file_id, green, self.engine.errors())
    }

    /// Apply an edit expressed as a byte range in the previous revision.
    pub fn apply_edit(
        &mut self,
        start: usize,
        end: usize,
        replacement: &str,
        file_id: FileId,
    ) -> LosslessParse {
        let edit = TextEdit::replace(
            TextRange::new(start as TextSize, end as TextSize),
            replacement,
        );
        self.version += 1;
        self.file_id = file_id;
        let green = self.engine.apply_edit(edit);
        LosslessParser::build_ast(self.engine.source(), file_id, green, self.engine.errors())
    }

    /// Find common prefix and suffix in bytes, always at UTF-8 boundaries.
    fn compute_single_edit(&self, new: &str) -> TextEdit {
        let old = self.engine.source();
        let start: usize = old
            .chars()
            .zip(new.chars())
            .take_while(|(a, b)| a == b)
            .map(|(c, _)| c.len_utf8())
            .sum();
        let suffix: usize = old[start..]
            .chars()
            .rev()
            .zip(new[start..].chars().rev())
            .take_while(|(a, b)| a == b)
            .map(|(c, _)| c.len_utf8())
            .sum();
        TextEdit::replace(
            TextRange::new(start as TextSize, (old.len() - suffix) as TextSize),
            &new[start..new.len() - suffix],
        )
    }

    /// Get the cached green tree if available.
    pub fn cached_tree(&self) -> Option<&GreenNode> {
        self.engine.tree()
    }

    /// Clear the cache.
    pub fn clear_cache(&mut self) {
        self.engine = IncrementalParserEngine::new();
    }

    /// Number of explicit edits applied by this parser.
    pub fn version(&self) -> u64 {
        self.version
    }
}

impl Default for IncrementalParser {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Event-Based Parsing Infrastructure
// ============================================================================

/// Event-based parser that uses verum_syntax's event infrastructure.
///
/// This parser demonstrates the connection between the event system and the
/// green tree building. It provides:
///
/// 1. Event emission via `EventBuilder` with Marker/precede pattern
/// 2. Event processing through `GreenTreeSink` to build green trees
/// 3. Lossless round-trip via proper trivia attachment
///
/// # Example
///
/// ```rust,ignore
/// use verum_parser::syntax_bridge::EventBasedParser;
/// use verum_ast::FileId;
///
/// let source = "fn foo() { let x = 1; }";
/// let file_id = FileId::new(0);
///
/// let parser = EventBasedParser::new();
/// let result = parser.parse(source, file_id);
///
/// // Events were emitted correctly
/// assert!(result.event_count > 0);
/// // Green tree was built from events
/// assert_eq!(result.green.kind(), SyntaxKind::SOURCE_FILE);
/// // Lossless round-trip
/// assert_eq!(result.green.text(), source);
/// ```
pub struct EventBasedParser {
    // One immutable canonical token buffer per parsing session.
    tokens: Shared<List<Token>>,
    expression_depth: usize,
}

/// Result of event-based parsing.
#[derive(Debug)]
pub struct EventBasedParse {
    /// The lossless green tree built from events.
    pub green: GreenNode,
    /// Number of events emitted during parsing.
    pub event_count: usize,
    /// Parse errors collected during event processing.
    pub errors: Vec<verum_syntax::ParseError>,
}

impl EventBasedParse {
    /// Get a navigable syntax tree (red tree facade).
    pub fn syntax(&self) -> SyntaxNode {
        SyntaxNode::new_root(self.green.clone())
    }

    /// Reconstruct the original source (lossless).
    pub fn text(&self) -> String {
        self.green.text()
    }

    /// Check if parsing succeeded without errors.
    pub fn ok(&self) -> bool {
        self.errors.is_empty()
    }
}

impl EventBasedParser {
    /// Create a new event-based parser.
    pub fn new() -> Self {
        Self {
            tokens: Shared::new(List::new()),
            expression_depth: 0,
        }
    }

    fn with_tokens(tokens: &List<RichToken>) -> Self {
        Self {
            tokens: Shared::new(tokens.iter().map(|token| token.token.clone()).collect()),
            expression_depth: 0,
        }
    }

    /// Parse source code using the event-based infrastructure.
    ///
    /// This method:
    /// 1. Tokenizes the source losslessly (preserving trivia)
    /// 2. Parses tokens emitting events via EventBuilder
    /// 3. Processes events through GreenTreeSink to build the green tree
    pub fn parse(&self, source: &str, file_id: FileId) -> EventBasedParse {
        // Phase 1: Lossless lexing to get tokens with trivia
        let lossless_lexer = LosslessLexer::new(source, file_id);
        let rich_tokens = lossless_lexer.tokenize();

        // Phase 2: Convert rich tokens to TokenSource for event processing
        let token_sources = self.convert_tokens_to_sources(source, &rich_tokens);

        // Phase 3: Parse using EventBuilder, emitting events
        let mut event_builder = EventBuilder::new();
        let session = Self::with_tokens(&rich_tokens);
        session.parse_with_events(source, &rich_tokens, &mut event_builder);

        session.finish_events(event_builder, &token_sources)
    }

    fn finish_events(&self, builder: EventBuilder, sources: &[TokenSource]) -> EventBasedParse {
        let events = builder.reorder();
        let event_count = events.len();
        // The green sink sees trivia as independent tokens. Capture the
        // offending source token before expansion, also for fragment parses.
        let mut position = 0;
        let mut ranges = List::new();
        for event in &events {
            match event {
                Event::Token { n_raw_tokens, .. } => position += usize::from(*n_raw_tokens),
                Event::Error { .. } => {
                    let range = self.tokens.get(position).map_or_else(
                        || {
                            let end = self.tokens.last().map_or(0, |token| token.span.end);
                            TextRange::new(end, end)
                        },
                        |token| TextRange::new(token.span.start, token.span.end),
                    );
                    ranges.push(range);
                }
                _ => {}
            }
        }
        let mut sink = GreenTreeSink::new();
        process(events, sources, &mut sink);
        let (green, errors) = sink.finish();
        let errors = errors.into_iter().zip(ranges)
            .map(|(err, range)| verum_syntax::ParseError::new(range, err.message))
            .collect();
        EventBasedParse { green, event_count, errors }
    }

    /// Parse source using events, emitting to the EventBuilder.
    ///
    /// This is a simplified recursive descent parser that demonstrates
    /// the Marker/precede pattern for building syntax trees.
    fn parse_with_events(
        &self,
        source: &str,
        tokens: &List<RichToken>,
        builder: &mut EventBuilder,
    ) {
        // Start the root SOURCE_FILE node
        let root = builder.start();

        // Track token position
        let mut pos = 0;
        let token_slice: Vec<_> = tokens.iter().collect();

        // Parse top-level items
        while pos < token_slice.len() {
            let token = &token_slice[pos];

            // Skip EOF
            if token.token.kind == TokenKind::Eof {
                // Emit the EOF token
                builder.token(SyntaxKind::EOF);
                pos += 1;
                continue;
            }

            // Try to parse a top-level item
            let (new_pos, parsed) = self.parse_item_events(source, &token_slice, pos, builder);
            if parsed {
                pos = new_pos;
            } else {
                // Couldn't parse - emit token as-is and move on
                let kind = token_kind_to_syntax_kind(&token.token.kind);
                builder.token(kind);
                pos += 1;
            }
        }

        // Complete the root node
        root.complete(builder, SyntaxKind::SOURCE_FILE);
    }

    /// Parse a top-level item (fn, type, etc.) using events.
    fn parse_item_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        // Attribute events are already committed, even when the next item is
        // missing or unfamiliar. Never replay '@' during top-level recovery.
        // Read the whole prefix iteratively, including while editing.
        let mut pos = start_pos;
        while tokens.get(pos).is_some_and(|t| matches!(t.token.kind, TokenKind::At)) {
            pos = self.parse_attribute_events(source, tokens, pos, builder);
        }
        let (end, parsed) = self.parse_declaration_events(source, tokens, pos, builder);
        (end, parsed || pos != start_pos)
    }

    fn parse_declaration_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        if start_pos >= tokens.len() {
            return (start_pos, false);
        }

        let head = self.skip_visibility(tokens, start_pos, false);
        let canonical = match tokens.get(head).map(|t| &t.token.kind) {
            Some(TokenKind::Theorem) => Some(SyntaxKind::THEOREM_DEF),
            Some(TokenKind::Lemma) => Some(SyntaxKind::LEMMA_DEF),
            Some(TokenKind::Corollary) => Some(SyntaxKind::COROLLARY_DEF),
            Some(TokenKind::Axiom) => Some(SyntaxKind::AXIOM_DEF),
            _ => self.protocol_decl_syntax_kind(tokens, start_pos),
        };
        if let Some(kind) = canonical {
            return self.canonical_item_events(tokens, start_pos, builder, kind);
        }

        let token = &tokens[start_pos];

        match &token.token.kind {
            // Visibility modifier - look ahead to determine item type
            TokenKind::Pub
            | TokenKind::Public
            | TokenKind::Internal
            | TokenKind::Protected
            | TokenKind::Private => {
                self.parse_item_with_visibility(source, tokens, start_pos, builder)
            }
            // Function modifiers - look ahead to determine if it's a function
            TokenKind::Async
            | TokenKind::Pure
            | TokenKind::Meta
            | TokenKind::Unsafe
            | TokenKind::Cofix => {
                self.parse_item_with_modifiers(source, tokens, start_pos, builder)
            }
            // Function definition
            TokenKind::Fn => {
                let (new_pos, parsed) =
                    self.parse_fn_def_events(source, tokens, start_pos, builder);
                (new_pos, parsed)
            }
            // Type definition
            TokenKind::Type => {
                let (new_pos, parsed) =
                    self.parse_type_def_events(source, tokens, start_pos, builder);
                (new_pos, parsed)
            }
            // Implement block
            TokenKind::Implement => {
                self.parse_impl_block_events(source, tokens, start_pos, builder)
            }
            // Using statement (context group alias)
            TokenKind::Using => self.parse_using_stmt_events(source, tokens, start_pos, builder),
            // Const definition
            TokenKind::Const => self.parse_const_def_events(tokens, start_pos, builder),
            // Static definition
            TokenKind::Static => self.parse_static_def_events(tokens, start_pos, builder),
            // Let statement (in script mode)
            TokenKind::Let => {
                let (new_pos, parsed) =
                    self.parse_let_stmt_events(source, tokens, start_pos, builder);
                (new_pos, parsed)
            }
            // Skip other tokens for now
            _ => (start_pos, false),
        }
    }

    /// Return the token index immediately following a visibility modifier
    /// (including any `(cog)` / `(crate)` / `(super)` / `(in path)` restriction),
    /// or `start_pos` if no visibility modifier starts at `start_pos`.
    ///
    /// Grammar (`grammar/verum.ebnf`):
    /// ```text
    /// visibility             = ( 'public' | 'pub' ) , [ visibility_restriction ]
    ///                        | 'internal' | 'protected' | 'private' | epsilon ;
    /// visibility_restriction = '(' , ( 'cog' | crate_alias | 'super' | 'in' , path ) , ')' ;
    /// ```
    fn skip_visibility(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        allow_field_colon_disambig: bool,
    ) -> usize {
        if start_pos >= tokens.len() {
            return start_pos;
        }
        match &tokens[start_pos].token.kind {
            TokenKind::Public | TokenKind::Pub => {
                let mut pos = start_pos + 1;
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LParen) {
                    pos += 1;
                    let mut depth = 1usize;
                    while pos < tokens.len() && depth > 0 {
                        match &tokens[pos].token.kind {
                            TokenKind::LParen => depth += 1,
                            TokenKind::RParen => depth -= 1,
                            TokenKind::LBrace | TokenKind::Semicolon | TokenKind::Eof => break,
                            _ => {}
                        }
                        pos += 1;
                    }
                }
                pos
            }
            TokenKind::Internal | TokenKind::Protected => {
                if allow_field_colon_disambig
                    && start_pos + 1 < tokens.len()
                    && matches!(tokens[start_pos + 1].token.kind, TokenKind::Colon)
                {
                    start_pos
                } else {
                    start_pos + 1
                }
            }
            TokenKind::Private => start_pos + 1,
            _ => start_pos,
        }
    }

    /// Parse an optional visibility modifier into a `SyntaxKind::VISIBILITY` node.
    ///
    /// Implements the full `visibility` production in `grammar/verum.ebnf`:
    /// `public`, `pub`, `public(cog)`, `public(crate)`, `public(super)`,
    /// `public(in path)`, `internal`, `protected`, and `private`.
    fn parse_visibility_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
        allow_field_colon_disambig: bool,
    ) -> (usize, bool) {
        if start_pos >= tokens.len() {
            return (start_pos, false);
        }

        let mut pos = start_pos;
        match &tokens[pos].token.kind {
            TokenKind::Public | TokenKind::Pub => {
                let vis_marker = builder.start();
                builder.token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
                pos += 1;

                // Optional visibility_restriction: '(' ( 'cog' | 'crate' | 'super' | 'in' path ) ')'
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LParen) {
                    builder.token(SyntaxKind::L_PAREN);
                    pos += 1;

                    if pos < tokens.len() {
                        match &tokens[pos].token.kind {
                            TokenKind::Cog | TokenKind::Super => {
                                builder.token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
                                pos += 1;
                            }
                            TokenKind::In => {
                                builder.token(SyntaxKind::IN_KW);
                                pos += 1;
                                let path_marker = builder.start();
                                let mut parsed_segment = false;

                                if pos < tokens.len()
                                    && matches!(tokens[pos].token.kind, TokenKind::Dot)
                                {
                                    builder.token(SyntaxKind::DOT);
                                    pos += 1;
                                }

                                while pos < tokens.len() {
                                    match &tokens[pos].token.kind {
                                        TokenKind::Ident(_)
                                        | TokenKind::SelfValue
                                        | TokenKind::Super
                                        | TokenKind::Cog => {
                                            builder.token(token_kind_to_syntax_kind(
                                                &tokens[pos].token.kind,
                                            ));
                                            pos += 1;
                                            parsed_segment = true;
                                            if pos < tokens.len()
                                                && matches!(
                                                    tokens[pos].token.kind,
                                                    TokenKind::Dot | TokenKind::ColonColon
                                                )
                                            {
                                                builder.token(token_kind_to_syntax_kind(
                                                    &tokens[pos].token.kind,
                                                ));
                                                pos += 1;
                                            } else {
                                                break;
                                            }
                                        }
                                        _ => break,
                                    }
                                }

                                if parsed_segment {
                                    path_marker.complete(builder, SyntaxKind::PATH);
                                } else {
                                    path_marker.abandon(builder);
                                    builder.error(
                                        "expected module path after 'in' in visibility restriction",
                                    );
                                }
                            }
                            TokenKind::RParen => {
                                builder.error(
                                    "expected 'cog', 'super', or 'in path' in visibility restriction",
                                );
                            }
                            _ => {
                                builder.error(
                                    "expected 'cog', 'super', or 'in path' in visibility restriction",
                                );
                                while pos < tokens.len()
                                    && !matches!(
                                        tokens[pos].token.kind,
                                        TokenKind::RParen
                                            | TokenKind::LBrace
                                            | TokenKind::Semicolon
                                            | TokenKind::Eof
                                    )
                                {
                                    builder
                                        .token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
                                    pos += 1;
                                }
                            }
                        }
                    }

                    while pos < tokens.len()
                        && !matches!(
                            tokens[pos].token.kind,
                            TokenKind::RParen
                                | TokenKind::LBrace
                                | TokenKind::Semicolon
                                | TokenKind::Eof
                        )
                    {
                        builder.error("unexpected token in visibility restriction");
                        builder.token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
                        pos += 1;
                    }

                    if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
                        builder.token(SyntaxKind::R_PAREN);
                        pos += 1;
                    } else {
                        builder.error("expected ')' to close visibility restriction");
                    }
                }

                vis_marker.complete(builder, SyntaxKind::VISIBILITY);
                (pos, true)
            }
            TokenKind::Internal | TokenKind::Protected => {
                if allow_field_colon_disambig
                    && pos + 1 < tokens.len()
                    && matches!(tokens[pos + 1].token.kind, TokenKind::Colon)
                {
                    return (start_pos, false);
                }
                let vis_marker = builder.start();
                builder.token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
                pos += 1;
                vis_marker.complete(builder, SyntaxKind::VISIBILITY);
                (pos, true)
            }
            TokenKind::Private => {
                let vis_marker = builder.start();
                builder.token(SyntaxKind::PRIVATE_KW);
                pos += 1;
                vis_marker.complete(builder, SyntaxKind::VISIBILITY);
                (pos, true)
            }
            _ => (start_pos, false),
        }
    }

    /// Parse an item that starts with a visibility modifier.
    fn parse_item_with_visibility(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let next_pos = self.skip_visibility(tokens, start_pos, false);
        if next_pos == start_pos || next_pos >= tokens.len() {
            return (start_pos, false);
        }

        match &tokens[next_pos].token.kind {
            TokenKind::Fn
            | TokenKind::Async
            | TokenKind::Pure
            | TokenKind::Meta
            | TokenKind::Unsafe
            | TokenKind::Cofix => self.parse_fn_def_events(source, tokens, start_pos, builder),
            TokenKind::Type => self.parse_type_def_events(source, tokens, start_pos, builder),
            TokenKind::Const => self.parse_const_def_events(tokens, start_pos, builder),
            TokenKind::Static => self.parse_static_def_events(tokens, start_pos, builder),
            TokenKind::Implement => self.parse_impl_block_events(source, tokens, start_pos, builder),
            TokenKind::Using => self.parse_using_stmt_events(source, tokens, start_pos, builder),
            _ => (start_pos, false),
        }
    }

    /// Parse an item that starts with function modifiers (async, pure, meta, unsafe, cofix).
    fn parse_item_with_modifiers(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        // Look ahead to see if this is a function definition
        let mut look_ahead = self.skip_visibility(tokens, start_pos, false);
        while look_ahead < tokens.len() {
            match &tokens[look_ahead].token.kind {
                TokenKind::Async
                | TokenKind::Pure
                | TokenKind::Meta
                | TokenKind::Unsafe
                | TokenKind::Cofix => {
                    look_ahead += 1;
                }
                TokenKind::Fn => {
                    // This is a function definition with modifiers
                    return self.parse_fn_def_events(source, tokens, start_pos, builder);
                }
                _ => break,
            }
        }
        (start_pos, false)
    }

    /// Parse an attribute (@name or @name(...)).
    fn parse_attribute_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> usize {
        let mut pos = start_pos;
        debug_assert!(matches!(tokens[pos].token.kind, TokenKind::At));

        let attr_marker = builder.start();

        // Emit '@'
        builder.token(SyntaxKind::AT);
        pos += 1;

        // Attribute names also admit keywords, e.g. @requires(...).
        if tokens.get(pos).is_some_and(|t| {
            matches!(t.token.kind, TokenKind::Ident(_)) || t.token.is_keyword()
        }) {
            builder.token(SyntaxKind::IDENT);
            pos += 1;
        }

        // Optional argument list
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LParen) {
            builder.token(SyntaxKind::L_PAREN);
            pos += 1;

            // Parse until closing paren
            let mut depth = 1;
            while pos < tokens.len() && depth > 0 {
                let token = &tokens[pos].token;
                // An unfinished argument list must not consume a subsequent
                // declaration. A keyword alone can be an attribute argument.
                let starts_item = token_kind_to_syntax_kind(&token.kind).can_start_item()
                    && tokens.get(pos + 1).is_some_and(|next| {
                        matches!(next.token.kind, TokenKind::Ident(_))
                            || token_kind_to_syntax_kind(&next.token.kind).can_start_item()
                    })
                    && source[tokens[pos - 1].token.span.end as usize..token.span.start as usize]
                        .contains('\n');
                if starts_item || matches!(token.kind, TokenKind::Eof) {
                    builder.error("expected ')' to close attribute");
                    break;
                }
                match &tokens[pos].token.kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    _ => {}
                }
                let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
                builder.token(kind);
                pos += 1;
            }
        }

        attr_marker.complete(builder, SyntaxKind::ATTRIBUTE);
        pos
    }

    /// Parse a function definition using events.
    /// Handles: [visibility] [async|pure|meta|unsafe|cofix]* fn[*] name[<generics>](params) [-> Type] [where ...] { body }
    fn parse_fn_def_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        // Look ahead past optional visibility and modifiers before emitting any events
        // so that backtracking never double-emits tokens.
        let mut look_ahead = self.skip_visibility(tokens, start_pos, false);
        while look_ahead < tokens.len()
            && matches!(
                tokens[look_ahead].token.kind,
                TokenKind::Async
                    | TokenKind::Pure
                    | TokenKind::Meta
                    | TokenKind::Unsafe
                    | TokenKind::Cofix
            )
        {
            look_ahead += 1;
        }
        if look_ahead >= tokens.len() || !matches!(tokens[look_ahead].token.kind, TokenKind::Fn) {
            return (start_pos, false);
        }
        let marker = tokens.get(look_ahead + 1).map(|token| &token.token.kind);
        let generator = matches!(marker, Some(TokenKind::Star));
        let name_pos = look_ahead + 1 + usize::from(generator);
        // A contextual keyword (including gen) is an identifier in this
        // position. Keep the normal identifier path allocation-free.
        let valid_name = self.tokens.get(name_pos).is_some_and(|token| {
            matches!(token.kind, TokenKind::Ident(_))
                || RecursiveParser::new(std::slice::from_ref(token), token.span.file_id)
                    .consume_ident_or_keyword()
                    .is_ok()
        });
        let after_name = tokens.get(name_pos + 1).map(|token| &token.token.kind);
        let misplaced = matches!(after_name, Some(TokenKind::Star | TokenKind::StarStar));
        if matches!(marker, Some(TokenKind::StarStar))
            || (generator && (!valid_name || !matches!(after_name, Some(TokenKind::Lt | TokenKind::LParen))))
            || (valid_name && misplaced)
        {
            // Leave the next declaration (including a possible async modifier)
            // untouched. No malformed header can become a semantic function.
            let end = name_pos + usize::from(valid_name && misplaced);
            for token in &tokens[start_pos..end] {
                builder.token(token_kind_to_syntax_kind(&token.token.kind));
            }
            builder.error(if misplaced || matches!(marker, Some(TokenKind::StarStar)) {
                "a generator marker is a single '*' immediately after 'fn'"
            } else if valid_name {
                "expected a parameter list after the generator name"
            } else {
                "expected a function name after 'fn*'"
            });
            return (end, true);
        }
        if !valid_name {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start FN_DEF node
        let fn_marker = builder.start();

        // Optional visibility (public, pub, public(cog|crate|super|in path), internal, protected, private)
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Optional modifiers: async, pure, meta, unsafe, cofix (can have multiple)
        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::Async => {
                    builder.token(SyntaxKind::ASYNC_KW);
                    pos += 1;
                }
                TokenKind::Pure => {
                    builder.token(SyntaxKind::PURE_KW);
                    pos += 1;
                }
                TokenKind::Meta => {
                    builder.token(SyntaxKind::META_KW);
                    pos += 1;
                }
                TokenKind::Unsafe => {
                    builder.token(SyntaxKind::UNSAFE_KW);
                    pos += 1;
                }
                TokenKind::Cofix => {
                    builder.token(SyntaxKind::COFIX_KW);
                    pos += 1;
                }
                _ => break,
            }
        }

        // Expect 'fn'
        builder.token(SyntaxKind::FN_KW);
        pos += 1;

        // Optional generator marker: *
        if generator {
            builder.token(SyntaxKind::STAR);
            pos += 1;
        }

        // Function name identifier
        builder.token(SyntaxKind::IDENT);
        pos += 1;

        // Optional generic parameters: <T, U>
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Lt) {
            let (new_pos, _) = self.parse_generic_params_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Parse parameter list
        let (new_pos, _) = self.parse_param_list_events(source, tokens, pos, builder);
        pos = new_pos;

        // Optional return type: -> Type
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RArrow) {
            builder.token(SyntaxKind::ARROW);
            pos += 1;

            // Parse return type
            let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // The context clause belongs to this signature. Leaving it to
        // module-level recovery would detach the entire function body.
        let mut has_contexts = false;
        while pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Using) {
            if has_contexts {
                builder.error("duplicate 'using' clause");
            }
            let (end, _) = self.canonical_events(tokens, pos, builder, SyntaxKind::USING_CLAUSE,
                |parser| {
                    parser.stream.expect(TokenKind::Using)?;
                    parser.parse_using_contexts()
                });
            pos = end;
            has_contexts = true;
        }

        // Optional where clause
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Where) {
            let (new_pos, _) = self.parse_where_clause_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Parse block body (or semicolon for declarations)
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LBrace) {
            let (new_pos, _) = self.parse_block_events(source, tokens, pos, builder);
            pos = new_pos;
        } else if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
            builder.token(SyntaxKind::SEMICOLON);
            pos += 1;
        }

        // Complete the FN_DEF node
        fn_marker.complete(builder, SyntaxKind::FN_DEF);
        (pos, true)
    }

    /// Parse generic parameters: <T, U: Bound, V = Default>
    fn parse_generic_params_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Lt) {
            return (start_pos, false);
        }

        let generics_marker = builder.start();
        builder.token(SyntaxKind::L_ANGLE);
        pos += 1;

        // Parse generic parameters
        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::Gt) {
            // Parse a single generic parameter
            let (new_pos, parsed) = self.parse_generic_param_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;

            // Consume comma if present
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                builder.token(SyntaxKind::COMMA);
                pos += 1;
            }
        }

        // Expect '>'
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Gt) {
            builder.token(SyntaxKind::R_ANGLE);
            pos += 1;
        }

        generics_marker.complete(builder, SyntaxKind::GENERIC_PARAMS);
        (pos, true)
    }

    /// Parse a single generic parameter: T or T: Bound or const N: Int
    fn parse_generic_param_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        if pos >= tokens.len() {
            return (start_pos, false);
        }

        let param_marker = builder.start();

        // Check for const generic: const N: Int
        if matches!(tokens[pos].token.kind, TokenKind::Const) {
            builder.token(SyntaxKind::CONST_KW);
            pos += 1;
        }

        // Expect identifier (type parameter name)
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Ident(_)) {
            if pos > start_pos {
                // Keep a partial const parameter inside the signature. A new
                // module-level const would consume the next item up to ';'.
                builder.error("expected a name after 'const' in generic parameters");
                param_marker.complete(builder, SyntaxKind::ERROR);
                return (pos, true);
            }
            param_marker.abandon(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::IDENT);
        pos += 1;

        // Optional bound: : Bound
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Colon) {
            builder.token(SyntaxKind::COLON);
            pos += 1;

            pos = self.parse_type_bounds_events(source, tokens, pos, builder);
        }

        // Optional default: = DefaultType
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Eq) {
            builder.token(SyntaxKind::EQ);
            pos += 1;

            let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        param_marker.complete(builder, SyntaxKind::GENERIC_PARAM);
        (pos, true)
    }

    /// Preserve each declared bound as a type node. Callable bounds use the
    /// same function-type parser as annotations, including async and rank-2.
    fn parse_type_bounds_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> usize {
        let mut pos = start_pos;
        let bounds_marker = builder.start();
        loop {
            let bound_marker = builder.start();
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Bang) {
                builder.token(SyntaxKind::BANG);
                pos += 1;
            }
            let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
            if !parsed {
                builder.error("expected a type bound");
            }
            bound_marker.complete(builder, SyntaxKind::TYPE_BOUND);
            if !parsed || pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Plus) {
                break;
            }
            builder.token(SyntaxKind::PLUS);
            pos += 1;
        }
        bounds_marker.complete(builder, SyntaxKind::BOUND_LIST);
        pos
    }

    /// Parse a where clause: where T: Bound, U: OtherBound
    fn parse_where_clause_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Where) {
            return (start_pos, false);
        }

        let where_marker = builder.start();
        builder.token(SyntaxKind::WHERE_KW);
        pos += 1;

        // Parse predicates
        while pos < tokens.len() {
            // Stop at block start or semicolon
            if matches!(
                tokens[pos].token.kind,
                TokenKind::LBrace | TokenKind::Semicolon
            ) {
                break;
            }

            let (new_pos, parsed) = self.parse_where_predicate_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;

            // Consume comma if present
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                builder.token(SyntaxKind::COMMA);
                pos += 1;
            } else {
                break;
            }
        }

        where_marker.complete(builder, SyntaxKind::WHERE_CLAUSE);
        (pos, true)
    }

    /// Parse a where predicate: T: Bound or meta N > 0
    fn parse_where_predicate_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        if pos >= tokens.len() {
            return (start_pos, false);
        }

        let pred_marker = builder.start();

        // Check for meta predicate
        if matches!(tokens[pos].token.kind, TokenKind::Meta) {
            builder.token(SyntaxKind::META_KW);
            pos += 1;
        } else if matches!(tokens[pos].token.kind, TokenKind::Type) {
            builder.token(SyntaxKind::TYPE_KW);
            pos += 1;
        }

        // Type or name
        let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
        if parsed {
            pos = new_pos;
        } else {
            pred_marker.rollback(builder);
            return (start_pos, false);
        }

        // Colon and bounds
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Colon) {
            builder.token(SyntaxKind::COLON);
            pos += 1;

            pos = self.parse_type_bounds_events(source, tokens, pos, builder);
        } else if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Eq) {
            builder.token(SyntaxKind::EQ);
            pos += 1;
            let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
            if !parsed {
                builder.error("expected a type after `=`");
            }
        }

        pred_marker.complete(builder, SyntaxKind::WHERE_PRED);
        (pos, true)
    }

    /// Parse a type definition using events.
    /// Handles: type aliases, records, variants, and protocols
    fn parse_type_def_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let after_vis = self.skip_visibility(tokens, start_pos, false);
        if after_vis >= tokens.len() || !matches!(tokens[after_vis].token.kind, TokenKind::Type) {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start TYPE_DEF node
        let type_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Consume 'type'
        builder.token(SyntaxKind::TYPE_KW);
        pos += 1;

        // A resource qualifier belongs to the declaration, before its name.
        if pos < tokens.len()
            && matches!(tokens[pos].token.kind, TokenKind::Affine | TokenKind::Linear)
        {
            builder.token(token_kind_to_syntax_kind(&tokens[pos].token.kind));
            pos += 1;
        }

        // Expect identifier (type name)
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Ident(_)) {
            builder.error("expected type name after 'type' or its resource qualifier");
            type_marker.complete(builder, SyntaxKind::ERROR);
            return (pos, true);
        }
        builder.token(SyntaxKind::IDENT);
        pos += 1;

        // Optional generic parameters: <T, U>
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Lt) {
            let (new_pos, _) = self.parse_generic_params_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Expect 'is'
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Is) {
            builder.error("expected 'is' after type declaration name");
            type_marker.complete(builder, SyntaxKind::ERROR);
            return (pos, true);
        }
        builder.token(SyntaxKind::IS_KW);
        pos += 1;

        // Parse type body based on what follows.
        let body_start = pos;
        if pos < tokens.len() {
            match &tokens[pos].token.kind {
                // Record type: type Foo is { x: Int, y: Int };
                TokenKind::LBrace => {
                    let (new_pos, _) = self.parse_field_list_events(source, tokens, pos, builder);
                    pos = new_pos;
                }
                // Check for variant or alias
                // Variant: type Foo is A | B | C;
                // Alias: type Foo is Bar;
                _ => {
                    // Look ahead to detect if this is a variant type (has |)
                    let is_variant = self.is_variant_type(tokens, pos);
                    if is_variant {
                        let (new_pos, _) =
                            self.parse_variant_list_events(source, tokens, pos, builder);
                        pos = new_pos;
                    } else {
                        // Type alias - parse a single type
                        let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
                        pos = new_pos;
                    }
                }
            }
        }

        if pos == body_start {
            builder.error("expected a type declaration body after 'is'");
            type_marker.complete(builder, SyntaxKind::ERROR);
            return (pos, true);
        }

        // Optional where clause
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Where) {
            let (new_pos, _) = self.parse_where_clause_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Expect semicolon
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
            builder.token(SyntaxKind::SEMICOLON);
            pos += 1;
        }

        type_marker.complete(builder, SyntaxKind::TYPE_DEF);
        (pos, true)
    }

    /// Check if the type definition starting at pos is a variant type (contains |)
    fn is_variant_type(&self, tokens: &[&RichToken], start_pos: usize) -> bool {
        let mut pos = start_pos;
        let mut brace_depth: usize = 0;
        let mut paren_depth: usize = 0;
        let mut angle_depth: usize = 0;

        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::Semicolon
                    if brace_depth == 0 && paren_depth == 0 && angle_depth == 0 =>
                {
                    return false;
                }
                TokenKind::Pipe if brace_depth == 0 && paren_depth == 0 && angle_depth == 0 => {
                    return true;
                }
                TokenKind::LBrace => brace_depth += 1,
                TokenKind::RBrace => brace_depth = brace_depth.saturating_sub(1),
                TokenKind::LParen => paren_depth += 1,
                TokenKind::RParen => paren_depth = paren_depth.saturating_sub(1),
                TokenKind::Lt => angle_depth += 1,
                TokenKind::Gt => angle_depth = angle_depth.saturating_sub(1),
                _ => {}
            }
            pos += 1;
        }
        false
    }

    /// Parse a field list: { field1: Type1, field2: Type2 }
    fn parse_field_list_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::LBrace) {
            return (start_pos, false);
        }

        let list_marker = builder.start();
        builder.token(SyntaxKind::L_BRACE);
        pos += 1;

        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RBrace) {
            let (new_pos, parsed) = self.parse_field_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;

            // Consume comma if present
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                builder.token(SyntaxKind::COMMA);
                pos += 1;
            }
        }

        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RBrace) {
            builder.token(SyntaxKind::R_BRACE);
            pos += 1;
        }

        list_marker.complete(builder, SyntaxKind::FIELD_LIST);
        (pos, true)
    }

    /// Parse a single field: [visibility] name: Type
    fn parse_field_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        if start_pos >= tokens.len() {
            return (start_pos, false);
        }

        let after_vis = self.skip_visibility(tokens, start_pos, true);
        let is_field_name = after_vis < tokens.len()
            && matches!(
                tokens[after_vis].token.kind,
                TokenKind::Ident(_) | TokenKind::Internal | TokenKind::Protected
            );
        if !is_field_name
            || after_vis + 1 >= tokens.len()
            || !matches!(tokens[after_vis + 1].token.kind, TokenKind::Colon)
        {
            return (start_pos, false);
        }

        let mut pos = start_pos;
        let field_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, true);
        pos = new_pos;

        // Field name (identifiers, or contextual `internal` / `protected` followed by `:`)
        builder.token(SyntaxKind::IDENT);
        pos += 1;

        // Colon
        builder.token(SyntaxKind::COLON);
        pos += 1;

        // Parse type
        let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
        pos = new_pos;

        field_marker.complete(builder, SyntaxKind::FIELD_DEF);
        (pos, true)
    }

    /// Parse a variant list: A | B(Int) | C { x: Int }
    fn parse_variant_list_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;
        let list_marker = builder.start();

        // Parse first variant
        let (new_pos, parsed) = self.parse_variant_events(source, tokens, pos, builder);
        if !parsed {
            list_marker.abandon(builder);
            return (start_pos, false);
        }
        pos = new_pos;

        // Parse additional variants separated by |
        while pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Pipe) {
            builder.token(SyntaxKind::PIPE);
            pos += 1;

            let (new_pos, parsed) = self.parse_variant_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;
        }

        list_marker.complete(builder, SyntaxKind::VARIANT_LIST);
        (pos, true)
    }

    /// Parse a single variant: Name | Name(Type) | Name { field: Type }
    /// Variant names can be identifiers or the special keywords None/Some
    fn parse_variant_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        // Variant names can be identifiers or the special core variant keywords None/Some/Ok/Err
        let is_variant_name = pos < tokens.len()
            && matches!(
                tokens[pos].token.kind,
                TokenKind::Ident(_)
                    | TokenKind::None
                    | TokenKind::Some
                    | TokenKind::Ok
                    | TokenKind::Err
            );
        if !is_variant_name {
            return (start_pos, false);
        }

        let variant_marker = builder.start();
        // Emit the appropriate syntax kind for the variant name
        let kind = match &tokens[pos].token.kind {
            TokenKind::None => SyntaxKind::NONE_KW,
            TokenKind::Some => SyntaxKind::SOME_KW,
            TokenKind::Ok => SyntaxKind::OK_KW,
            TokenKind::Err => SyntaxKind::ERR_KW,
            _ => SyntaxKind::IDENT,
        };
        builder.token(kind);
        pos += 1;

        // Check for tuple variant: Name(Type1, Type2)
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LParen) {
            builder.token(SyntaxKind::L_PAREN);
            pos += 1;

            while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RParen) {
                let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
                pos = new_pos;

                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                    builder.token(SyntaxKind::COMMA);
                    pos += 1;
                } else {
                    break;
                }
            }

            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
                builder.token(SyntaxKind::R_PAREN);
                pos += 1;
            }
        }
        // Check for struct variant: Name { field: Type }
        else if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LBrace) {
            let (new_pos, _) = self.parse_field_list_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        variant_marker.complete(builder, SyntaxKind::VARIANT_DEF);
        (pos, true)
    }

    /// Parse an implement block using events.
    /// Format: [visibility] implement [Protocol for] Type { items }
    fn parse_impl_block_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let after_vis = self.skip_visibility(tokens, start_pos, false);
        if after_vis >= tokens.len()
            || !matches!(tokens[after_vis].token.kind, TokenKind::Implement)
        {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start IMPL_BLOCK node
        let impl_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Consume 'implement'
        builder.token(SyntaxKind::IMPLEMENT_KW);
        pos += 1;

        // Parse protocol or type - simplified: consume until '{' or 'for'
        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::LBrace => break,
                TokenKind::For => {
                    builder.token(SyntaxKind::FOR_KW);
                    pos += 1;
                }
                _ => {
                    let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
                    builder.token(kind);
                    pos += 1;
                }
            }
        }

        // Parse block body
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LBrace) {
            let (new_pos, _) = self.parse_block_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        impl_marker.complete(builder, SyntaxKind::IMPL_BLOCK);
        (pos, true)
    }

    /// Parse a using statement (context group alias) using events.
    /// Format: [visibility] using Name = [Context1, Context2];
    fn parse_using_stmt_events(
        &self,
        _source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let after_vis = self.skip_visibility(tokens, start_pos, false);
        if after_vis >= tokens.len() || !matches!(tokens[after_vis].token.kind, TokenKind::Using) {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start USING_STMT node
        let using_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Consume 'using'
        builder.token(SyntaxKind::USING_KW);
        pos += 1;

        // Consume until semicolon (simplified)
        while pos < tokens.len() {
            let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
            builder.token(kind);
            if matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
                pos += 1;
                break;
            }
            pos += 1;
        }

        using_marker.complete(builder, SyntaxKind::CONTEXT_GROUP_DEF);
        (pos, true)
    }

    /// Parse a const definition using events.
    /// Format: [visibility] const NAME: Type = value;
    fn parse_const_def_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let after_vis = self.skip_visibility(tokens, start_pos, false);
        if after_vis >= tokens.len() || !matches!(tokens[after_vis].token.kind, TokenKind::Const) {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start CONST_DEF node
        let const_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Consume 'const'
        builder.token(SyntaxKind::CONST_KW);
        pos += 1;

        // Consume until semicolon (simplified)
        while pos < tokens.len() {
            let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
            builder.token(kind);
            if matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
                pos += 1;
                break;
            }
            pos += 1;
        }

        const_marker.complete(builder, SyntaxKind::CONST_DEF);
        (pos, true)
    }

    /// Parse a static definition using events.
    /// Format: [visibility] static NAME: Type = value;
    fn parse_static_def_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let after_vis = self.skip_visibility(tokens, start_pos, false);
        if after_vis >= tokens.len() || !matches!(tokens[after_vis].token.kind, TokenKind::Static) {
            return (start_pos, false);
        }

        let mut pos = start_pos;

        // Start STATIC_DEF node
        let static_marker = builder.start();

        // Optional visibility
        let (new_pos, _) = self.parse_visibility_events(tokens, pos, builder, false);
        pos = new_pos;

        // Consume 'static'
        builder.token(SyntaxKind::STATIC_KW);
        pos += 1;

        // Consume until semicolon (simplified)
        while pos < tokens.len() {
            let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
            builder.token(kind);
            if matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
                pos += 1;
                break;
            }
            pos += 1;
        }

        static_marker.complete(builder, SyntaxKind::STATIC_DEF);
        (pos, true)
    }

    // Contextual keywords may be names in patterns but not in every
    // expression position. Ask the compiler about a single word only.
    // In particular, never feed the rest of a nested expression back
    // through the recursive parser.
    fn binding_name(token: &Token) -> bool {
        if matches!(token.kind, TokenKind::Ident(_)) {
            return true;
        }
        token.kind.is_keyword_like()
            && RecursiveParser::new(std::slice::from_ref(token), token.span.file_id)
                .parse_pattern_no_or()
                .is_ok_and(|pat| matches!(pat.kind, PatternKind::Ident { .. }))
    }

    fn contextual_path_name(token: &Token) -> bool {
        token.kind.is_keyword_like()
            && RecursiveParser::new(std::slice::from_ref(token), token.span.file_id)
                .parse_expr()
                .is_ok_and(|expr| matches!(expr.kind, verum_ast::ExprKind::Path(ref path)
                    if path.as_ident().is_some()))
    }

    /// The identifier and its modifiers belong to the same pattern. On a
    /// failed match the caller may retry from the original input position.
    fn identifier_pattern(
        &self,
        tokens: &[&RichToken],
        start: usize,
        builder: &mut EventBuilder,
    ) -> Option<usize> {
        let mut pos = start;
        for modifier in [TokenKind::Ref, TokenKind::Mut] {
            if tokens.get(pos).is_some_and(|t| t.token.kind == modifier) {
                pos += 1;
            }
        }
        if !tokens.get(pos).is_some_and(|t| Self::binding_name(&t.token)) {
            return None;
        }
        let pattern = builder.start();
        for token in &tokens[start..pos] {
            builder.token(token_kind_to_syntax_kind(&token.token.kind));
        }
        builder.token(SyntaxKind::IDENT);
        pattern.complete(builder, SyntaxKind::IDENT_PAT);
        Some(pos + 1)
    }

    /// Parse a let statement using events.
    fn parse_let_stmt_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        // Start LET_STMT node
        let let_marker = builder.start();

        // Expect 'let'
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Let) {
            let_marker.abandon(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::LET_KW);
        pos += 1;

        let Some(end) = self.identifier_pattern(tokens, pos, builder) else {
            let_marker.rollback(builder);
            return (start_pos, false);
        };
        pos = end;

        // Optional type annotation: : Type
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Colon) {
            builder.token(SyntaxKind::COLON);
            pos += 1;

            let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Expect '='
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Eq) {
            builder.token(SyntaxKind::EQ);
            pos += 1;

            // Parse expression
            let (new_pos, _) = self.parse_expr_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        // Optional semicolon
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
            builder.token(SyntaxKind::SEMICOLON);
            pos += 1;
        }

        let_marker.complete(builder, SyntaxKind::LET_STMT);
        (pos, true)
    }

    /// Parse a parameter list using events.
    fn parse_param_list_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        // Start PARAM_LIST node
        let params_marker = builder.start();

        // Expect '('
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::LParen) {
            params_marker.abandon(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::L_PAREN);
        pos += 1;

        // Parse parameters
        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RParen) {
            // Parse a single parameter
            let (new_pos, parsed) = self.parse_param_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;

            // Consume comma if present
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                builder.token(SyntaxKind::COMMA);
                pos += 1;
            }
        }

        // Expect ')'
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
            builder.token(SyntaxKind::R_PAREN);
            pos += 1;
        }

        params_marker.complete(builder, SyntaxKind::PARAM_LIST);
        (pos, true)
    }

    /// Parse a single parameter using events.
    fn parse_param_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        // Skip if we hit ')' or EOF
        if pos >= tokens.len()
            || matches!(tokens[pos].token.kind, TokenKind::RParen | TokenKind::Eof)
        {
            return (pos, false);
        }

        // Check if this is a self parameter
        // Patterns: self, &self, &mut self, %self
        let is_self_param = self.is_self_param_start(tokens, pos);

        if is_self_param {
            return self.parse_self_param_events(tokens, pos, builder);
        }

        // Regular parameter: pattern: Type
        let param_marker = builder.start();

        let Some(end) = self.identifier_pattern(tokens, pos, builder) else {
            param_marker.rollback(builder);
            return (start_pos, false);
        };
        pos = end;

        // Optional type annotation: : Type
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Colon) {
            builder.token(SyntaxKind::COLON);
            pos += 1;

            let (new_pos, _) = self.parse_type_events(source, tokens, pos, builder);
            pos = new_pos;
        }

        param_marker.complete(builder, SyntaxKind::PARAM);
        (pos, true)
    }

    /// Check if the current position starts a self parameter.
    fn is_self_param_start(&self, tokens: &[&RichToken], pos: usize) -> bool {
        if pos >= tokens.len() {
            return false;
        }

        match &tokens[pos].token.kind {
            // self
            TokenKind::SelfValue => true,
            // &self or &mut self
            TokenKind::Ampersand => {
                if pos + 1 < tokens.len() {
                    matches!(
                        tokens[pos + 1].token.kind,
                        TokenKind::SelfValue | TokenKind::Mut
                    )
                } else {
                    false
                }
            }
            // %self (owned self)
            TokenKind::Percent => {
                pos + 1 < tokens.len() && matches!(tokens[pos + 1].token.kind, TokenKind::SelfValue)
            }
            _ => false,
        }
    }

    /// Parse a self parameter (self, &self, &mut self, %self).
    fn parse_self_param_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;
        let param_marker = builder.start();

        match &tokens[pos].token.kind {
            // self
            TokenKind::SelfValue => {
                builder.token(SyntaxKind::SELF_VALUE_KW);
                pos += 1;
            }
            // &self or &mut self
            TokenKind::Ampersand => {
                builder.token(SyntaxKind::AMP);
                pos += 1;

                // Check for mut
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Mut) {
                    builder.token(SyntaxKind::MUT_KW);
                    pos += 1;
                }

                // Expect self
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::SelfValue) {
                    builder.token(SyntaxKind::SELF_VALUE_KW);
                    pos += 1;
                } else {
                    param_marker.rollback(builder);
                    return (start_pos, false);
                }
            }
            // %self (owned self)
            TokenKind::Percent => {
                builder.token(SyntaxKind::PERCENT);
                pos += 1;

                // Expect self
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::SelfValue) {
                    builder.token(SyntaxKind::SELF_VALUE_KW);
                    pos += 1;
                } else {
                    param_marker.rollback(builder);
                    return (start_pos, false);
                }
            }
            _ => {
                param_marker.rollback(builder);
                return (start_pos, false);
            }
        }

        param_marker.complete(builder, SyntaxKind::SELF_PARAM);
        (pos, true)
    }

    /// Parse a type using events.
    ///
    /// Handles: path types, reference types, tuple types, etc.
    fn parse_type_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let pos = start_pos;

        if pos >= tokens.len() {
            return (pos, false);
        }

        match &tokens[pos].token.kind {
            TokenKind::Fn | TokenKind::Async =>
                self.parse_callable_type_events(tokens, pos, builder),
            // Reference types: &T, &mut T, &checked T, &checked mut T, &unsafe T, &unsafe mut T
            TokenKind::Ampersand => self.parse_reference_type_events(source, tokens, pos, builder),
            // Tuple types: (T1, T2, ...)
            TokenKind::LParen => self.parse_tuple_type_events(source, tokens, pos, builder),
            // Path types: Ident<T>
            TokenKind::Ident(_) | TokenKind::SelfType => {
                self.parse_path_type_events(source, tokens, pos, builder)
            }
            _ => (start_pos, false),
        }
    }

    /// Use the canonical callable grammar for the extent and validation of this
    /// lossless node. In particular, rank-2 binders and contexts must not be
    /// recognized by a second reduced grammar in the editor.
    fn parse_callable_type_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        self.canonical_events(tokens, start_pos, builder, SyntaxKind::FUNCTION_TYPE,
            |parser| parser.parse_type_with_lookahead())
    }

    /// Classify protocol declarations (both `protocol`/`context protocol` and
    /// `[unsafe] [context] type ... is protocol ...`) using bounded linear
    /// lookahead so the lossless CST delegates directly to the canonical
    /// compiler grammar without maintaining a second reduced protocol parser.
    fn protocol_decl_syntax_kind(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
    ) -> Option<SyntaxKind> {
        let mut pos = self.skip_visibility(tokens, start_pos, false);
        if pos >= tokens.len() {
            return None;
        }
        match &tokens[pos].token.kind {
            TokenKind::Protocol => return Some(SyntaxKind::PROTOCOL_DEF),
            TokenKind::Context => {
                let next = pos + 1;
                if next >= tokens.len() {
                    return None;
                }
                return match &tokens[next].token.kind {
                    TokenKind::Protocol => Some(SyntaxKind::PROTOCOL_DEF),
                    TokenKind::Type => Some(SyntaxKind::TYPE_DEF),
                    _ => None,
                };
            }
            TokenKind::Unsafe => {
                pos += 1;
                if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Type) {
                    return None;
                }
            }
            TokenKind::Type => {}
            _ => return None,
        }
        // `pos` is now at `TokenKind::Type`. Scan boundedly up to `is` at depth 0
        // and check whether the body starts with `protocol`.
        pos += 1;
        if pos < tokens.len()
            && matches!(tokens[pos].token.kind, TokenKind::Affine | TokenKind::Linear)
        {
            pos += 1;
        }
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::Ident(_)) {
            return None;
        }
        pos += 1;
        let mut angle_depth = 0usize;
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::Lt => angle_depth += 1,
                TokenKind::Gt => angle_depth = angle_depth.saturating_sub(1),
                TokenKind::GtGt => angle_depth = angle_depth.saturating_sub(2),
                TokenKind::LParen => paren_depth += 1,
                TokenKind::RParen => paren_depth = paren_depth.saturating_sub(1),
                TokenKind::LBracket => bracket_depth += 1,
                TokenKind::RBracket => bracket_depth = bracket_depth.saturating_sub(1),
                TokenKind::Is if angle_depth == 0 && paren_depth == 0 && bracket_depth == 0 => {
                    return (pos + 1 < tokens.len()
                        && matches!(tokens[pos + 1].token.kind, TokenKind::Protocol))
                    .then_some(SyntaxKind::TYPE_DEF);
                }
                TokenKind::LBrace | TokenKind::Semicolon | TokenKind::Eof
                    if angle_depth == 0 && paren_depth == 0 && bracket_depth == 0 =>
                {
                    return None;
                }
                _ => {}
            }
            pos += 1;
        }
        None
    }

    /// Use the compiler's grammar for the extent of a lossless subtree.
    /// Preserves all recovered parser diagnostics at their offending token spans.
    fn canonical_events<T>(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
        kind: SyntaxKind,
        parse: impl FnOnce(&mut RecursiveParser<'_>) -> Result<T, ParseError>,
    ) -> (usize, bool) {
        self.canonical_events_inner(tokens, start_pos, builder, kind, parse, |_, _, _| 0)
    }

    /// Canonical item bridge preserving leading `VISIBILITY` wrapper CST nodes
    /// so IDE navigation/highlighting sees the declared item name directly.
    fn canonical_item_events(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
        kind: SyntaxKind,
    ) -> (usize, bool) {
        self.canonical_events_inner(
            tokens, start_pos, builder, kind,
            |parser| parser.parse_item(),
            |item, declaration, builder| {
                let (vis, _) = self.parse_visibility_events(declaration, 0, builder, false);
                vis + Self::proof_header_events(item, &declaration[vis..], builder)
            },
        )
    }

    /// The compiler has already located each binder, including any nested
    /// comma-separated arguments in dependent types. Use those byte ranges to
    /// expose the same parameter structure as a function without re-parsing
    /// the proposition or guessing where a proof ends.
    fn proof_header_events(item: &Item, tokens: &[&RichToken], builder: &mut EventBuilder) -> usize {
        let (generics, params) = match &item.kind {
            ItemKind::Theorem(d) | ItemKind::Lemma(d) | ItemKind::Corollary(d) =>
                (&d.generics, &d.params),
            ItemKind::Axiom(d) => (&d.generics, &d.params),
            _ => return 0,
        };
        // Even when a contextual keyword is used as a name it is an IDENT
        // at this point in a successfully parsed declaration.
        builder.token(token_kind_to_syntax_kind(&tokens[0].token.kind));
        builder.token(SyntaxKind::IDENT);
        let mut pos = 2;
        let emit_to = |pos: &mut usize, end: u32, builder: &mut EventBuilder| {
            while *pos < tokens.len() && tokens[*pos].token.span.start < end {
                builder.token(token_kind_to_syntax_kind(&tokens[*pos].token.kind));
                *pos += 1;
            }
        };
        if let Some(last) = generics.last() {
            let list = builder.start();
            emit_to(&mut pos, last.span.end, builder);
            if tokens.get(pos).is_some_and(|t| matches!(t.token.kind, TokenKind::Gt)) {
                builder.token(SyntaxKind::R_ANGLE);
                pos += 1;
            }
            list.complete(builder, SyntaxKind::GENERIC_PARAMS);
        }
        if !tokens.get(pos).is_some_and(|t| matches!(t.token.kind, TokenKind::LParen)) {
            return pos;
        }
        let list = builder.start();
        builder.token(SyntaxKind::L_PAREN);
        pos += 1;
        for param in params {
            emit_to(&mut pos, param.span.start, builder);
            let marker = builder.start();
            let kind = if let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind {
                if matches!(pattern.kind, PatternKind::Ident { .. }) {
                    emit_to(&mut pos, pattern.span.start, builder);
                    let ident = builder.start();
                    emit_to(&mut pos, pattern.span.end, builder);
                    ident.complete(builder, SyntaxKind::IDENT_PAT);
                }
                emit_to(&mut pos, ty.span.start, builder);
                let ty_kind = match &ty.kind {
                    TypeKind::Path(_) => Some(SyntaxKind::PATH_TYPE),
                    TypeKind::Function { .. } | TypeKind::Rank2Function { .. } =>
                        Some(SyntaxKind::FUNCTION_TYPE),
                    TypeKind::Generic { .. } => Some(SyntaxKind::GENERIC_TYPE),
                    TypeKind::Reference { .. }
                    | TypeKind::CheckedReference { .. }
                    | TypeKind::UnsafeReference { .. } => Some(SyntaxKind::REFERENCE_TYPE),
                    _ if ty.kind.primitive_name().is_some() && tokens.get(pos)
                        .is_some_and(|t| matches!(t.token.kind, TokenKind::Ident(_))) =>
                        Some(SyntaxKind::PATH_TYPE),
                    _ => None,
                };
                if let Some(kind) = ty_kind {
                    let type_marker = builder.start();
                    emit_to(&mut pos, ty.span.end, builder);
                    type_marker.complete(builder, kind);
                }
                SyntaxKind::PARAM
            } else {
                SyntaxKind::SELF_PARAM
            };
            emit_to(&mut pos, param.span.end, builder);
            marker.complete(builder, kind);
        }
        if tokens.get(pos).is_some_and(|t| matches!(t.token.kind, TokenKind::Comma)) {
            builder.token(SyntaxKind::COMMA);
            pos += 1;
        }
        if tokens.get(pos).is_some_and(|t| matches!(t.token.kind, TokenKind::RParen)) {
            builder.token(SyntaxKind::R_PAREN);
            pos += 1;
        }
        list.complete(builder, SyntaxKind::PARAM_LIST);
        pos
    }

    fn canonical_events_inner<T>(
        &self,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
        kind: SyntaxKind,
        parse: impl FnOnce(&mut RecursiveParser<'_>) -> Result<T, ParseError>,
        emit_header: impl FnOnce(&T, &[&RichToken], &mut EventBuilder) -> usize,
    ) -> (usize, bool) {
        let input = &self.tokens.as_slice()[start_pos..];
        if input.is_empty() || input[0].kind == TokenKind::Eof {
            return (start_pos, false);
        }
        debug_assert_eq!(input[0].span, tokens[start_pos].token.span);
        let mut parser = RecursiveParser::new(input, input[0].span.file_id);
        let result = parse(&mut parser);
        let mut consumed = parser.stream.position().max(1).min(input.len());
        while consumed > 1 && input[consumed - 1].kind == TokenKind::Eof {
            consumed -= 1;
        }
        let mut all_errors = parser.errors;
        let marker = builder.start();
        if let Ok(parsed) = &result && all_errors.is_empty() {
            let offset = emit_header(parsed, &tokens[start_pos..start_pos + consumed], builder);
            for token in &input[offset..consumed] {
                builder.token(token_kind_to_syntax_kind(&token.kind));
            }
            marker.complete(builder, kind);
        } else {
            if let Err(error) = result {
                all_errors.push(error);
            }
            all_errors.sort_by_key(|err| err.span.start);
            let mut err_idx = 0usize;
            for token in &input[..consumed] {
                while err_idx < all_errors.len() && all_errors[err_idx].span.start <= token.span.start
                {
                    builder.error(all_errors[err_idx].to_string());
                    err_idx += 1;
                }
                builder.token(token_kind_to_syntax_kind(&token.kind));
            }
            while err_idx < all_errors.len() {
                builder.error(all_errors[err_idx].to_string());
                err_idx += 1;
            }
            marker.complete(builder, SyntaxKind::ERROR);
        }
        (start_pos + consumed, true)
    }

    /// Parse a reference type: &T, &mut T, &checked T, &checked mut T, &unsafe T, &unsafe mut T
    fn parse_reference_type_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;
        let type_marker = builder.start();

        // Expect &
        if !matches!(tokens[pos].token.kind, TokenKind::Ampersand) {
            type_marker.rollback(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::AMP);
        pos += 1;

        // Check for modifiers: checked, unsafe, mut
        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::Checked => {
                    builder.token(SyntaxKind::CHECKED_KW);
                    pos += 1;
                }
                TokenKind::Unsafe => {
                    builder.token(SyntaxKind::UNSAFE_KW);
                    pos += 1;
                }
                TokenKind::Mut => {
                    builder.token(SyntaxKind::MUT_KW);
                    pos += 1;
                }
                _ => break,
            }
        }

        // Parse the referenced type
        let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
        if !parsed {
            type_marker.rollback(builder);
            return (start_pos, false);
        }
        pos = new_pos;

        type_marker.complete(builder, SyntaxKind::REFERENCE_TYPE);
        (pos, true)
    }

    /// Parse a tuple type: (T1, T2, ...)
    fn parse_tuple_type_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;
        let type_marker = builder.start();

        // Expect (
        if !matches!(tokens[pos].token.kind, TokenKind::LParen) {
            type_marker.rollback(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::L_PAREN);
        pos += 1;

        // Parse types separated by commas
        let mut first = true;
        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RParen) {
            if !first {
                if matches!(tokens[pos].token.kind, TokenKind::Comma) {
                    builder.token(SyntaxKind::COMMA);
                    pos += 1;
                } else {
                    break;
                }
            }
            first = false;

            let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;
        }

        // Expect )
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
            builder.token(SyntaxKind::R_PAREN);
            pos += 1;
        }

        type_marker.complete(builder, SyntaxKind::TUPLE_TYPE);
        (pos, true)
    }

    /// Parse a path type: Ident<T, U>
    fn parse_path_type_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;
        let type_marker = builder.start();

        // Expect identifier or Self
        match &tokens[pos].token.kind {
            TokenKind::Ident(_) => {
                builder.token(SyntaxKind::IDENT);
                pos += 1;
            }
            TokenKind::SelfType => {
                builder.token(SyntaxKind::SELF_TYPE_KW);
                pos += 1;
            }
            _ => {
                type_marker.rollback(builder);
                return (start_pos, false);
            }
        }

        // Check for generic args <T, U>
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Lt) {
            builder.token(SyntaxKind::L_ANGLE);
            pos += 1;

            // Parse generic arguments
            let mut first = true;
            while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::Gt) {
                if !first {
                    if matches!(tokens[pos].token.kind, TokenKind::Comma) {
                        builder.token(SyntaxKind::COMMA);
                        pos += 1;
                    } else {
                        break;
                    }
                }
                first = false;

                let (new_pos, parsed) = self.parse_type_events(source, tokens, pos, builder);
                if !parsed {
                    // Fallback: emit as raw token
                    let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
                    builder.token(kind);
                    pos += 1;
                } else {
                    pos = new_pos;
                }
            }

            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Gt) {
                builder.token(SyntaxKind::R_ANGLE);
                pos += 1;
            }
        }

        type_marker.complete(builder, SyntaxKind::PATH_TYPE);
        (pos, true)
    }

    /// Parse a block using events, returning its completed marker.
    fn parse_block_events_marked(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, Option<CompletedMarker>) {
        let mut pos = start_pos;

        // Start BLOCK node
        let block_marker = builder.start();

        // Expect '{'
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::LBrace) {
            block_marker.abandon(builder);
            return (start_pos, None);
        }
        builder.token(SyntaxKind::L_BRACE);
        pos += 1;

        // Parse statements inside block
        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RBrace) {
            // Try to parse a statement
            let (new_pos, parsed) = self.parse_stmt_events(source, tokens, pos, builder);
            if parsed {
                pos = new_pos;
            } else {
                // Emit unknown token and continue
                let kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
                builder.token(kind);
                pos += 1;
            }
        }

        // Expect '}'
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RBrace) {
            builder.token(SyntaxKind::R_BRACE);
            pos += 1;
        }

        let completed = block_marker.complete(builder, SyntaxKind::BLOCK);
        (pos, Some(completed))
    }

    /// Parse a block using events.
    fn parse_block_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let (pos, completed) = self.parse_block_events_marked(source, tokens, start_pos, builder);
        (pos, completed.is_some())
    }

    /// Parse a statement using events.
    fn parse_stmt_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        if start_pos >= tokens.len() {
            return (start_pos, false);
        }

        match &tokens[start_pos].token.kind {
            TokenKind::Let => self.parse_let_stmt_events(source, tokens, start_pos, builder),
            TokenKind::Return => {
                let mut pos = start_pos;
                let stmt_marker = builder.start();

                builder.token(SyntaxKind::RETURN_KW);
                pos += 1;

                // Optional expression
                if pos < tokens.len()
                    && !matches!(
                        tokens[pos].token.kind,
                        TokenKind::Semicolon | TokenKind::RBrace
                    )
                {
                    let (new_pos, _) = self.parse_expr_events(source, tokens, pos, builder);
                    pos = new_pos;
                }

                // Optional semicolon
                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Semicolon) {
                    builder.token(SyntaxKind::SEMICOLON);
                    pos += 1;
                }

                stmt_marker.complete(builder, SyntaxKind::RETURN_STMT);
                (pos, true)
            }
            // Keep the semicolon inside the statement, outside the
            // expression. A trailing expression without one remains a value.
            _ => {
                let stmt = builder.start();
                let (new_pos, parsed) = self.parse_expr_events(source, tokens, start_pos, builder);
                if parsed
                    && new_pos < tokens.len()
                    && matches!(tokens[new_pos].token.kind, TokenKind::Semicolon)
                {
                    builder.token(SyntaxKind::SEMICOLON);
                    stmt.complete(builder, SyntaxKind::EXPR_STMT);
                    (new_pos + 1, true)
                } else {
                    stmt.abandon(builder);
                    (new_pos, parsed)
                }
            }
        }
    }

    /// Parse an expression using events (handles primary and binary operators).
    fn parse_expr_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        // Every recursive expression path shares a single depth budget,
        // including parenthesized arguments, blocks and ordinary calls.
        const MAX_EXPRESSION_NESTING: usize = 64;
        if self.expression_depth > MAX_EXPRESSION_NESTING {
            let error = builder.start();
            builder.error("Maximum expression nesting (64) exceeded");
            let mut pos = start_pos;
            let mut depth = 0;
            while let Some(token) = tokens.get(pos) {
                match token.token.kind {
                    TokenKind::Eof | TokenKind::Semicolon => break,
                    TokenKind::Comma if depth == 0 => break,
                    TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
                    TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                        if depth == 0 {
                            break;
                        }
                        depth -= 1;
                    }
                    _ => {}
                }
                builder.token(token_kind_to_syntax_kind(&token.token.kind));
                pos += 1;
            }
            error.complete(builder, SyntaxKind::ERROR);
            return (pos, pos > start_pos);
        }
        let nested = Self {
            tokens: self.tokens.clone(),
            expression_depth: self.expression_depth + 1,
        };
        nested.parse_expr_inner(source, tokens, start_pos, builder)
    }

    fn parse_expr_inner(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        if tokens.get(start_pos).is_some_and(|token| matches!(token.token.kind, TokenKind::Yield)) {
            return self.canonical_events(tokens, start_pos, builder, SyntaxKind::YIELD_EXPR,
                |parser| parser.parse_expr());
        }
        // Member access binds on both sides before a binary operator.
        let (mut pos, lhs_marker) =
            self.parse_member_expr_events(source, tokens, start_pos, builder);
        let Some(mut lhs) = lhs_marker else {
            return (start_pos, false);
        };

        // Wrap binary operations via CompletedMarker::precede into BINARY_EXPR nodes
        while pos < tokens.len() {
            match &tokens[pos].token.kind {
                TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::EqEq
                | TokenKind::BangEq
                | TokenKind::Lt
                | TokenKind::Gt
                | TokenKind::LtEq
                | TokenKind::GtEq
                | TokenKind::AmpersandAmpersand
                | TokenKind::PipePipe
                | TokenKind::Implies
                | TokenKind::Iff => {
                    let bin_marker = lhs.precede(builder);
                    let op_kind = token_kind_to_syntax_kind(&tokens[pos].token.kind);
                    builder.token(op_kind);
                    pos += 1;

                    // Parse right operand
                    let (new_pos, _) = self.parse_member_expr_events(source, tokens, pos, builder);
                    pos = new_pos;
                    lhs = bin_marker.complete(builder, SyntaxKind::BINARY_EXPR);
                }
                _ => break,
            }
        }

        (pos, true)
    }

    /// A chain of field reads has one receiver and a flat sequence of members.
    /// A method owns its arguments and starts a new receiver for the next read.
    fn parse_member_expr_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, Option<CompletedMarker>) {
        let (mut pos, primary) =
            self.parse_primary_expr_events(source, tokens, start_pos, builder);
        let Some(mut receiver) = primary else {
            return (start_pos, None);
        };
        let member_at = |at: usize| {
            tokens.get(at).is_some_and(|t| matches!(t.token.kind, TokenKind::Dot))
                && tokens.get(at + 1).is_some_and(|t| {
                    matches!(t.token.kind, TokenKind::Ident(_)) || t.token.kind.is_keyword_like()
                })
        };
        let method_at = |at: usize| {
            tokens.get(at + 2).is_some_and(|t| matches!(t.token.kind, TokenKind::LParen))
        };
        let mut members = 0;
        while member_at(pos) {
            if members == 128 {
                builder.error("Maximum member chain length (128) exceeded");
                break;
            }
            let marker = receiver.precede(builder);
            let call = method_at(pos);
            loop {
                builder.token(SyntaxKind::DOT);
                builder.token(token_kind_to_syntax_kind(&tokens[pos + 1].token.kind));
                pos += 2;
                members += 1;
                if call || members == 128 || !member_at(pos) || method_at(pos) {
                    break;
                }
            }
            if call {
                (pos, _) = self.parse_arg_list_events(source, tokens, pos, builder);
                receiver = marker.complete(builder, SyntaxKind::METHOD_CALL_EXPR);
            } else {
                receiver = marker.complete(builder, SyntaxKind::FIELD_EXPR);
            }
        }
        (pos, Some(receiver))
    }

    /// Parse a primary expression using events, returning its completed marker.
    fn parse_primary_expr_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, Option<CompletedMarker>) {
        if start_pos >= tokens.len() {
            return (start_pos, None);
        }

        let mut pos = start_pos;
        let expr_marker = builder.start();

        match &tokens[pos].token.kind {
            // Literals
            TokenKind::Integer(_) => {
                builder.token(SyntaxKind::INT_LITERAL);
                pos += 1;
                let completed = expr_marker.complete(builder, SyntaxKind::LITERAL_EXPR);
                (pos, Some(completed))
            }
            TokenKind::Float(_) => {
                builder.token(SyntaxKind::FLOAT_LITERAL);
                pos += 1;
                let completed = expr_marker.complete(builder, SyntaxKind::LITERAL_EXPR);
                (pos, Some(completed))
            }
            TokenKind::Text(_) => {
                builder.token(SyntaxKind::STRING_LITERAL);
                pos += 1;
                let completed = expr_marker.complete(builder, SyntaxKind::LITERAL_EXPR);
                (pos, Some(completed))
            }
            TokenKind::True => {
                builder.token(SyntaxKind::TRUE_KW);
                pos += 1;
                let completed = expr_marker.complete(builder, SyntaxKind::LITERAL_EXPR);
                (pos, Some(completed))
            }
            TokenKind::False => {
                builder.token(SyntaxKind::FALSE_KW);
                pos += 1;
                let completed = expr_marker.complete(builder, SyntaxKind::LITERAL_EXPR);
                (pos, Some(completed))
            }
            // Contextual names use the same path and call nodes as ordinary
            // identifiers. A block or comprehension keeps its introducer.
            _ if matches!(tokens[pos].token.kind, TokenKind::Ident(_))
                || (!tokens.get(pos + 1).is_some_and(|t|
                    matches!(t.token.kind, TokenKind::LBrace | TokenKind::LBracket))
                    && Self::contextual_path_name(&tokens[pos].token)) => {
                builder.token(SyntaxKind::IDENT);
                pos += 1;

                // Check for function call
                let completed =
                    if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::LParen) {
                        let (new_pos, _) = self.parse_arg_list_events(source, tokens, pos, builder);
                        pos = new_pos;
                        expr_marker.complete(builder, SyntaxKind::CALL_EXPR)
                    } else {
                        expr_marker.complete(builder, SyntaxKind::PATH_EXPR)
                    };
                (pos, Some(completed))
            }
            // Parenthesized expression
            TokenKind::LParen => {
                builder.token(SyntaxKind::L_PAREN);
                pos += 1;

                // Parse inner expression
                let (new_pos, _) = self.parse_expr_events(source, tokens, pos, builder);
                pos = new_pos;

                if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
                    builder.token(SyntaxKind::R_PAREN);
                    pos += 1;
                }

                let completed = expr_marker.complete(builder, SyntaxKind::PAREN_EXPR);
                (pos, Some(completed))
            }
            // Block expression
            TokenKind::LBrace => {
                expr_marker.abandon(builder);
                self.parse_block_events_marked(source, tokens, pos, builder)
            }
            _ => {
                expr_marker.abandon(builder);
                (start_pos, None)
            }
        }
    }

    /// Parse argument list using events.
    fn parse_arg_list_events(
        &self,
        source: &str,
        tokens: &[&RichToken],
        start_pos: usize,
        builder: &mut EventBuilder,
    ) -> (usize, bool) {
        let mut pos = start_pos;

        let args_marker = builder.start();

        // Expect '('
        if pos >= tokens.len() || !matches!(tokens[pos].token.kind, TokenKind::LParen) {
            args_marker.abandon(builder);
            return (start_pos, false);
        }
        builder.token(SyntaxKind::L_PAREN);
        pos += 1;

        // Parse arguments
        while pos < tokens.len() && !matches!(tokens[pos].token.kind, TokenKind::RParen) {
            let (new_pos, parsed) = self.parse_expr_events(source, tokens, pos, builder);
            if !parsed {
                break;
            }
            pos = new_pos;

            // Consume comma if present
            if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::Comma) {
                builder.token(SyntaxKind::COMMA);
                pos += 1;
            }
        }

        // Expect ')'
        if pos < tokens.len() && matches!(tokens[pos].token.kind, TokenKind::RParen) {
            builder.token(SyntaxKind::R_PAREN);
            pos += 1;
        } else if tokens.get(pos).is_none_or(|t| {
            matches!(t.token.kind, TokenKind::Eof | TokenKind::Semicolon | TokenKind::RBrace)
        }) {
            // An unsupported argument starter alone does not imply a missing ')'.
            builder.error("Expected ')' after call arguments");
        }

        args_marker.complete(builder, SyntaxKind::ARG_LIST);
        (pos, true)
    }

    /// Convert rich tokens to TokenSource format for event processing.
    fn convert_tokens_to_sources(
        &self,
        source: &str,
        tokens: &List<RichToken>,
    ) -> Vec<TokenSource> {
        let mut sources = Vec::new();

        for rich_token in tokens.iter() {
            // Convert leading trivia
            let leading: Vec<TriviaSource> = rich_token
                .leading_trivia
                .items
                .iter()
                .map(|item| TriviaSource {
                    kind: trivia_kind_to_syntax_kind(item.kind),
                    text: item.text.clone(),
                })
                .collect();

            // Convert trailing trivia
            let trailing: Vec<TriviaSource> = rich_token
                .trailing_trivia
                .items
                .iter()
                .map(|item| TriviaSource {
                    kind: trivia_kind_to_syntax_kind(item.kind),
                    text: item.text.clone(),
                })
                .collect();

            // Get main token text
            let span = &rich_token.token.span;
            let text =
                if (span.start as usize) < source.len() && (span.end as usize) <= source.len() {
                    source[span.start as usize..span.end as usize].to_string()
                } else {
                    String::new()
                };

            sources.push(TokenSource {
                kind: token_kind_to_syntax_kind(&rich_token.token.kind),
                text,
                leading_trivia: leading,
                trailing_trivia: trailing,
            });
        }

        sources
    }
}

impl Default for EventBasedParser {
    fn default() -> Self {
        Self::new()
    }
}

impl EventBasedParser {
    /// Parse source as a complete module (top-level items).
    ///
    /// This is the default parsing mode using a default file ID.
    pub fn parse_source(source: &str) -> EventBasedParse {
        let parser = Self::new();
        let file_id = FileId::new(0);
        parser.parse_internal(source, file_id)
    }

    /// Parse source as a single top-level item.
    pub fn parse_item(source: &str) -> EventBasedParse {
        // For items, we wrap in a SOURCE_FILE but only parse one item
        let parser = Self::new();
        parser.parse_item_internal(source)
    }

    /// Parse source as a block (statements within braces).
    pub fn parse_block(source: &str) -> EventBasedParse {
        let parser = Self::new();
        parser.parse_block_internal(source)
    }

    /// Parse source as a single statement.
    pub fn parse_statement(source: &str) -> EventBasedParse {
        let parser = Self::new();
        parser.parse_statement_internal(source)
    }

    /// Parse source as an expression.
    pub fn parse_expression(source: &str) -> EventBasedParse {
        let parser = Self::new();
        parser.parse_expression_internal(source)
    }

    /// Parse source as a type.
    pub fn parse_type(source: &str) -> EventBasedParse {
        let parser = Self::new();
        parser.parse_type_internal(source)
    }

    /// Every module entry point uses the same session initialization.
    fn parse_internal(&self, source: &str, file_id: FileId) -> EventBasedParse {
        self.parse(source, file_id)
    }

    fn parse_item_internal(&self, source: &str) -> EventBasedParse {
        self.parse_fragment(source, Self::parse_item_events)
    }

    fn parse_block_internal(&self, source: &str) -> EventBasedParse {
        self.parse_fragment(source, Self::parse_block_events)
    }

    fn parse_statement_internal(&self, source: &str) -> EventBasedParse {
        self.parse_fragment(source, Self::parse_stmt_events)
    }

    fn parse_expression_internal(&self, source: &str) -> EventBasedParse {
        self.parse_fragment(source, Self::parse_expr_events)
    }

    fn parse_type_internal(&self, source: &str) -> EventBasedParse {
        self.parse_fragment(source, Self::parse_type_events)
    }

    /// Parse fragments with the same single canonical token buffer as modules.
    /// The selected grammar rule receives a fully initialized session, including
    /// when nested callable syntax appears in an item, statement or expression.
    fn parse_fragment(
        &self,
        source: &str,
        rule: fn(&Self, &str, &[&RichToken], usize, &mut EventBuilder) -> (usize, bool),
    ) -> EventBasedParse {
        let rich_tokens = LosslessLexer::new(source, FileId::new(0)).tokenize();
        let session = Self::with_tokens(&rich_tokens);
        let token_sources = self.convert_tokens_to_sources(source, &rich_tokens);
        let token_slice: Vec<_> = rich_tokens.iter().collect();
        let mut event_builder = EventBuilder::new();
        let root = event_builder.start();
        if !token_slice.is_empty() {
            let _ = rule(&session, source, &token_slice, 0, &mut event_builder);
        }
        root.complete(&mut event_builder, SyntaxKind::SOURCE_FILE);
        session.finish_events(event_builder, &token_sources)
    }

}

/// Convert lexer trivia kind to syntax kind.
fn trivia_kind_to_syntax_kind(kind: LexerTriviaKind) -> SyntaxKind {
    match kind {
        LexerTriviaKind::Whitespace => SyntaxKind::WHITESPACE,
        LexerTriviaKind::Newline => SyntaxKind::NEWLINE,
        LexerTriviaKind::LineComment => SyntaxKind::LINE_COMMENT,
        LexerTriviaKind::BlockComment => SyntaxKind::BLOCK_COMMENT,
        LexerTriviaKind::DocComment => SyntaxKind::DOC_COMMENT,
        LexerTriviaKind::InnerDocComment => SyntaxKind::DOC_COMMENT,
        // Shebang and BOM are file-prefix trivia in the lossless tree;
        // they map to dedicated syntax kinds (SHEBANG, BYTE_ORDER_MARK)
        // so formatters / lossless reconstruction round-trip exactly,
        // but the parser ignores them as it does line comments.
        LexerTriviaKind::Shebang => SyntaxKind::SHEBANG,
        LexerTriviaKind::ByteOrderMark => SyntaxKind::BYTE_ORDER_MARK,
    }
}

// Note: `token_kind_to_syntax_kind` is imported from `crate::recovery`, which
// owns the single authoritative exhaustive TokenKind -> SyntaxKind table.

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lossless_parse_simple() {
        let source = "fn foo() { }";
        let file_id = FileId::new(0);

        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);

        assert!(result.ok(), "Parse should succeed");
        assert_eq!(result.text(), source, "Should reconstruct source exactly");
    }

    #[test]
    fn test_lossless_parse_with_comments() {
        let source = "// Comment\nfn foo() { /* inline */ }";
        let file_id = FileId::new(0);

        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);

        assert!(result.ok(), "Parse should succeed");
        assert_eq!(result.text(), source, "Should preserve comments");
    }

    #[test]
    fn test_lossless_parse_with_whitespace() {
        let source = "fn   foo  (   )   {   }";
        let file_id = FileId::new(0);

        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);

        assert!(result.ok(), "Parse should succeed");
        assert_eq!(result.text(), source, "Should preserve whitespace");
    }

    #[test]
    fn test_incremental_parser() {
        let source = "fn foo() { }";
        let file_id = FileId::new(0);

        let mut parser = IncrementalParser::new();
        let result = parser.parse(source, file_id);

        assert!(result.ok());
        assert!(parser.cached_tree().is_some());

        // Apply edit: change "foo" to "bar"
        let result2 = parser.apply_edit(3, 6, "bar", file_id);
        assert!(result2.ok());
        assert_eq!(result2.text(), "fn bar() { }");
    }

    #[test]
    fn test_syntax_navigation() {
        let source = "fn foo() { let x = 1; }";
        let file_id = FileId::new(0);

        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);

        let syntax = result.syntax();
        assert_eq!(syntax.kind(), SyntaxKind::SOURCE_FILE);

        // Find first token
        let first_token = syntax.first_token();
        assert!(first_token.is_some());
        assert_eq!(first_token.unwrap().text(), "fn");
    }

    // ========================================================================
    // Event-Based Parser Integration Tests
    // ========================================================================

    #[test]
    fn test_event_based_parser_simple_function() {
        let source = "fn foo() { }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        // Verify events were emitted
        assert!(result.event_count > 0, "Events should be emitted");

        // Verify green tree was built
        assert_eq!(
            result.green.kind(),
            SyntaxKind::SOURCE_FILE,
            "Root should be SOURCE_FILE"
        );

        // Verify lossless round-trip
        assert_eq!(
            result.text(),
            source,
            "Should reconstruct source exactly via event-based parsing"
        );
    }

    #[test]
    fn test_event_based_parser_with_let() {
        let source = "fn foo() { let x = 1; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert!(result.ok(), "Parse should succeed without errors");
        assert!(result.event_count > 5, "Should have multiple events");
        assert_eq!(result.text(), source, "Should preserve all text");

        // Navigate the tree to verify structure
        let syntax = result.syntax();
        assert_eq!(syntax.kind(), SyntaxKind::SOURCE_FILE);
    }

    #[test]
    fn test_event_based_parser_with_comments() {
        let source = "// Leading comment\nfn foo() { /* inline */ }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        // Comments should be preserved in the green tree
        assert_eq!(
            result.text(),
            source,
            "Comments should be preserved in event-based parsing"
        );
    }

    #[test]
    fn test_event_based_parser_with_whitespace() {
        let source = "fn   foo  (   )   {   }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        // Whitespace should be preserved
        assert_eq!(
            result.text(),
            source,
            "Whitespace should be preserved in event-based parsing"
        );
    }

    #[test]
    fn test_event_based_parser_type_definition() {
        let source = "type Point is { x: Float, y: Float };";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(result.text(), source, "Type definition should round-trip");
    }

    #[test]
    fn test_event_based_parser_expressions() {
        let source = "fn main() { let x = 1 + 2; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(result.text(), source, "Binary expression should round-trip");
    }

    #[test]
    fn test_event_based_parser_function_with_params() {
        let source = "fn add(a: Int, b: Int) { return a; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(
            result.text(),
            source,
            "Function with parameters should round-trip"
        );
    }

    #[test]
    fn test_event_based_parser_function_with_return_type() {
        let source = "fn foo() -> Int { return 42; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(
            result.text(),
            source,
            "Function with return type should round-trip"
        );
    }

    #[test]
    fn test_event_based_parser_call_expression() {
        let source = "fn main() { print(42); }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(result.text(), source, "Call expression should round-trip");
    }

    #[test]
    fn test_event_based_parser_multiple_statements() {
        let source = "fn main() { let x = 1; let y = 2; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(
            result.text(),
            source,
            "Multiple statements should round-trip"
        );
    }

    #[test]
    fn test_event_based_parser_tree_structure() {
        let source = "fn foo() { let x = 1; }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        let syntax = result.syntax();

        // Verify root is SOURCE_FILE
        assert_eq!(syntax.kind(), SyntaxKind::SOURCE_FILE);

        // Traverse to find FN_DEF
        let mut found_fn_def = false;
        for child in syntax.children() {
            if child.kind() == SyntaxKind::FN_DEF {
                found_fn_def = true;
                break;
            }
        }
        assert!(found_fn_def, "Should find FN_DEF node in syntax tree");
    }

    #[test]
    fn test_event_based_parser_vs_lossless_parser_equivalence() {
        let source = "fn foo() { let x = 1; }";
        let file_id = FileId::new(0);

        // Parse with both parsers
        let lossless_parser = LosslessParser::new();
        let lossless_result = lossless_parser.parse(source, file_id);

        let event_parser = EventBasedParser::new();
        let event_result = event_parser.parse(source, file_id);

        // Both should produce the same text reconstruction
        assert_eq!(
            lossless_result.text(),
            event_result.text(),
            "Both parsers should produce the same text reconstruction"
        );

        // Both should have SOURCE_FILE as root
        assert_eq!(
            lossless_result.syntax().kind(),
            event_result.syntax().kind()
        );
    }

    #[test]
    fn test_event_based_parser_empty_function() {
        let source = "fn empty() { }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(result.text(), source);
        assert!(result.ok());
    }

    #[test]
    fn test_event_based_parser_nested_blocks() {
        let source = "fn outer() { { let x = 1; } }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(result.text(), source, "Nested blocks should round-trip");
    }

    #[test]
    fn test_event_based_parser_complex_source() {
        let source = r#"// Module header
fn add(a: Int, b: Int) -> Int {
    return a + b;
}

fn main() {
    let result = add(1, 2);
}"#;
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        assert_eq!(
            result.text(),
            source,
            "Complex source with multiple functions should round-trip"
        );
    }

    #[test]
    fn test_event_count_matches_structure() {
        let source = "fn f() { }";
        let file_id = FileId::new(0);

        let parser = EventBasedParser::new();
        let result = parser.parse(source, file_id);

        // Should have events for:
        // - SOURCE_FILE (start + finish)
        // - FN_DEF (start + finish)
        // - PARAM_LIST (start + finish)
        // - BLOCK (start + finish)
        // - Plus token events
        // This is a basic sanity check
        assert!(
            result.event_count >= 8,
            "Should have at least 8 events for minimal function"
        );
    }
}
