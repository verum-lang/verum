//! Semantic tokens from syntax tree
//!
//! Provides semantic highlighting by traversing the lossless syntax tree.
//! Maps SyntaxKind to LSP SemanticTokenType for rich syntax highlighting.
//!
//! Features:
//! - Full document semantic tokens (textDocument/semanticTokens/full)
//! - Range-based semantic tokens (textDocument/semanticTokens/range)
//! - Context-aware token classification (distinguishes functions, types, etc.)
//! - Delta encoding for incremental updates

use tower_lsp::lsp_types::*;
use verum_ast::FileId;
use verum_parser::syntax_bridge::LosslessParser;
use verum_syntax::{SyntaxElement, SyntaxKind, SyntaxNode, SyntaxToken};

// ==================== Token Type Enum ====================

/// Semantic token types supported by Verum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum SemanticTokenType {
    Namespace = 0,
    Type = 1,
    Class = 2,
    Enum = 3,
    Interface = 4,
    Struct = 5,
    TypeParameter = 6,
    Parameter = 7,
    Variable = 8,
    Property = 9,
    EnumMember = 10,
    Event = 11,
    Function = 12,
    Method = 13,
    Macro = 14,
    Keyword = 15,
    Modifier = 16,
    Comment = 17,
    String = 18,
    Number = 19,
    Regexp = 20,
    Operator = 21,
    Decorator = 22,
}

impl SemanticTokenType {
    /// Get all token types as LSP legend.
    pub fn legend() -> Vec<tower_lsp::lsp_types::SemanticTokenType> {
        vec![
            tower_lsp::lsp_types::SemanticTokenType::NAMESPACE,
            tower_lsp::lsp_types::SemanticTokenType::TYPE,
            tower_lsp::lsp_types::SemanticTokenType::CLASS,
            tower_lsp::lsp_types::SemanticTokenType::ENUM,
            tower_lsp::lsp_types::SemanticTokenType::INTERFACE,
            tower_lsp::lsp_types::SemanticTokenType::STRUCT,
            tower_lsp::lsp_types::SemanticTokenType::TYPE_PARAMETER,
            tower_lsp::lsp_types::SemanticTokenType::PARAMETER,
            tower_lsp::lsp_types::SemanticTokenType::VARIABLE,
            tower_lsp::lsp_types::SemanticTokenType::PROPERTY,
            tower_lsp::lsp_types::SemanticTokenType::ENUM_MEMBER,
            tower_lsp::lsp_types::SemanticTokenType::EVENT,
            tower_lsp::lsp_types::SemanticTokenType::FUNCTION,
            tower_lsp::lsp_types::SemanticTokenType::METHOD,
            tower_lsp::lsp_types::SemanticTokenType::MACRO,
            tower_lsp::lsp_types::SemanticTokenType::KEYWORD,
            tower_lsp::lsp_types::SemanticTokenType::MODIFIER,
            tower_lsp::lsp_types::SemanticTokenType::COMMENT,
            tower_lsp::lsp_types::SemanticTokenType::STRING,
            tower_lsp::lsp_types::SemanticTokenType::NUMBER,
            tower_lsp::lsp_types::SemanticTokenType::REGEXP,
            tower_lsp::lsp_types::SemanticTokenType::OPERATOR,
            tower_lsp::lsp_types::SemanticTokenType::DECORATOR,
        ]
    }
}

// ==================== Token Modifier Enum ====================

/// Semantic token modifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum SemanticTokenModifier {
    Declaration = 0,
    Definition = 1,
    Readonly = 2,
    Static = 3,
    Deprecated = 4,
    Abstract = 5,
    Async = 6,
    Modification = 7,
    Documentation = 8,
    DefaultLibrary = 9,
    /// Unsafe reference tier (&unsafe)
    Unsafe = 10,
    /// Checked reference tier (&checked)
    Checked = 11,
}

impl SemanticTokenModifier {
    /// Get all token modifiers as LSP legend.
    pub fn legend() -> Vec<tower_lsp::lsp_types::SemanticTokenModifier> {
        vec![
            tower_lsp::lsp_types::SemanticTokenModifier::DECLARATION,
            tower_lsp::lsp_types::SemanticTokenModifier::DEFINITION,
            tower_lsp::lsp_types::SemanticTokenModifier::READONLY,
            tower_lsp::lsp_types::SemanticTokenModifier::STATIC,
            tower_lsp::lsp_types::SemanticTokenModifier::DEPRECATED,
            tower_lsp::lsp_types::SemanticTokenModifier::ABSTRACT,
            tower_lsp::lsp_types::SemanticTokenModifier::ASYNC,
            tower_lsp::lsp_types::SemanticTokenModifier::MODIFICATION,
            tower_lsp::lsp_types::SemanticTokenModifier::DOCUMENTATION,
            tower_lsp::lsp_types::SemanticTokenModifier::DEFAULT_LIBRARY,
            // Custom modifiers for Verum-specific constructs
            tower_lsp::lsp_types::SemanticTokenModifier::new("unsafe"),
            tower_lsp::lsp_types::SemanticTokenModifier::new("checked"),
        ]
    }
}

// ==================== Provider ====================

/// Provides semantic tokens from syntax tree.
pub struct SemanticTokenProvider;

impl SemanticTokenProvider {
    /// Create a new semantic token provider.
    pub fn new() -> Self {
        Self
    }

    /// Get semantic tokens legend.
    pub fn legend() -> SemanticTokensLegend {
        SemanticTokensLegend {
            token_types: SemanticTokenType::legend(),
            token_modifiers: SemanticTokenModifier::legend(),
        }
    }

    /// Compute semantic tokens for source code.
    pub fn compute(&self, source: &str, file_id: FileId) -> SemanticTokensResult {
        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);
        let root = result.syntax();

        let mut tokens = Vec::new();
        let line_index = LineIndex::new(source);

        self.collect_tokens_contextual(&root, &line_index, &mut tokens, None);

        // Sort by position
        tokens.sort_by_key(|a| a.start);

        // Convert to relative positions
        let relative_tokens = self.to_relative_tokens(&tokens, &line_index, None);

        SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data: relative_tokens,
        })
    }

    /// Compute semantic tokens for a specific range.
    pub fn compute_range(
        &self,
        source: &str,
        file_id: FileId,
        range: Range,
    ) -> SemanticTokensResult {
        let parser = LosslessParser::new();
        let result = parser.parse(source, file_id);
        let root = result.syntax();

        let mut tokens = Vec::new();
        let line_index = LineIndex::new(source);

        // Collect all tokens
        self.collect_tokens_contextual(&root, &line_index, &mut tokens, None);

        // Sort by position
        tokens.sort_by_key(|a| a.start);

        // Convert to relative positions, filtering per-line segments to the requested range
        let relative_tokens = self.to_relative_tokens(&tokens, &line_index, Some(range));

        SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data: relative_tokens,
        })
    }

    /// Collect semantic tokens with context awareness.
    #[allow(clippy::only_used_in_recursion)]
    fn collect_tokens_contextual(
        &self,
        node: &SyntaxNode,
        line_index: &LineIndex<'_>,
        tokens: &mut Vec<RawSemanticToken>,
        context: Option<NodeContext>,
    ) {
        let node_kind = node.kind();

        // Determine context for children based on current node kind
        let child_context = match node_kind {
            SyntaxKind::FN_DEF => Some(NodeContext::FunctionDef),
            SyntaxKind::TYPE_DEF => Some(NodeContext::TypeDef),
            SyntaxKind::PROTOCOL_DEF => Some(NodeContext::ProtocolDef),
            SyntaxKind::IMPL_BLOCK => Some(NodeContext::ImplBlock),
            SyntaxKind::PARAM_LIST => Some(NodeContext::ParamList),
            SyntaxKind::PARAM => Some(NodeContext::Parameter),
            SyntaxKind::GENERIC_PARAMS => Some(NodeContext::GenericParams),
            SyntaxKind::TYPE_PARAM => Some(NodeContext::TypeParam),
            SyntaxKind::LET_STMT => Some(NodeContext::LetBinding),
            SyntaxKind::CALL_EXPR => Some(NodeContext::CallExpr),
            SyntaxKind::METHOD_CALL_EXPR => Some(NodeContext::MethodCallExpr),
            SyntaxKind::FIELD_EXPR => Some(NodeContext::FieldAccess),
            SyntaxKind::PATH_TYPE => Some(NodeContext::TypePath),
            SyntaxKind::REFERENCE_TYPE => Some(NodeContext::ReferenceType),
            SyntaxKind::GENERIC_TYPE => Some(NodeContext::TypePath),
            SyntaxKind::ATTRIBUTE => Some(NodeContext::Attribute),
            SyntaxKind::CONST_DEF => Some(NodeContext::ConstDef),
            SyntaxKind::STATIC_DEF => Some(NodeContext::StaticDef),
            SyntaxKind::MODULE_DEF => Some(NodeContext::ModuleDef),
            SyntaxKind::META_DEF => Some(NodeContext::MacroDef),
            SyntaxKind::FIELD_DEF => Some(NodeContext::FieldDef),
            SyntaxKind::VARIANT_DEF => Some(NodeContext::VariantDef),
            SyntaxKind::ASYNC_EXPR => Some(NodeContext::AsyncExpr),
            SyntaxKind::MATCH_ARM => Some(NodeContext::MatchArm),
            SyntaxKind::FOR_EXPR => Some(NodeContext::ForLoop),
            // Proof constructs
            SyntaxKind::THEOREM_DEF => Some(NodeContext::TheoremDef),
            SyntaxKind::LEMMA_DEF => Some(NodeContext::LemmaDef),
            SyntaxKind::AXIOM_DEF => Some(NodeContext::AxiomDef),
            SyntaxKind::COROLLARY_DEF => Some(NodeContext::CorollaryDef),
            SyntaxKind::PROOF_BLOCK => Some(NodeContext::ProofBlock),
            SyntaxKind::CALC_BLOCK => Some(NodeContext::CalcChain),
            // Context system
            SyntaxKind::CONTEXT_DEF => Some(NodeContext::ContextDef),
            _ => context,
        };

        // Process this node's direct children
        for child in node.children() {
            match child {
                SyntaxElement::Token(token) => {
                    if let Some(semantic_token) =
                        self.classify_token_with_context(&token, node_kind, child_context)
                    {
                        let range = token.text_range();
                        tokens.push(RawSemanticToken {
                            start: range.start(),
                            len: range.len(),
                            token_type: semantic_token.0 as u32,
                            modifiers: semantic_token.1,
                        });
                    }
                }
                SyntaxElement::Node(child_node) => {
                    self.collect_tokens_contextual(&child_node, line_index, tokens, child_context);
                }
            }
        }
    }

    /// Classify a syntax token with context information.
    fn classify_token_with_context(
        &self,
        token: &SyntaxToken,
        parent_kind: SyntaxKind,
        context: Option<NodeContext>,
    ) -> Option<(SemanticTokenType, u32)> {
        let kind = token.kind();
        let _ = parent_kind; // Used in identifier classification below

        // Handle comments (always the same)
        match kind {
            SyntaxKind::LINE_COMMENT | SyntaxKind::BLOCK_COMMENT => {
                return Some((SemanticTokenType::Comment, 0));
            }
            SyntaxKind::DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT => {
                return Some((
                    SemanticTokenType::Comment,
                    1 << SemanticTokenModifier::Documentation as u32,
                ));
            }
            SyntaxKind::WHITESPACE | SyntaxKind::NEWLINE => return None,
            _ => {}
        }

        // Keywords with modifiers
        if kind.is_keyword() {
            return match kind {
                // Modifiers
                SyntaxKind::PUB_KW
                | SyntaxKind::PUBLIC_KW
                | SyntaxKind::INTERNAL_KW
                | SyntaxKind::PROTECTED_KW
                | SyntaxKind::PRIVATE_KW
                | SyntaxKind::MUT_KW
                | SyntaxKind::CONST_KW
                | SyntaxKind::STATIC_KW
                | SyntaxKind::PURE_KW
                | SyntaxKind::AFFINE_KW
                | SyntaxKind::LINEAR_KW => Some((SemanticTokenType::Modifier, 0)),

                // Async keyword with async modifier
                SyntaxKind::ASYNC_KW => Some((
                    SemanticTokenType::Keyword,
                    1 << SemanticTokenModifier::Async as u32,
                )),

                // Proof declaration keywords - special highlighting with declaration modifier
                SyntaxKind::THEOREM_KW
                | SyntaxKind::LEMMA_KW
                | SyntaxKind::AXIOM_KW
                | SyntaxKind::COROLLARY_KW => Some((
                    SemanticTokenType::Keyword,
                    1 << SemanticTokenModifier::Declaration as u32,
                )),

                // Proof structure keywords
                SyntaxKind::PROOF_KW | SyntaxKind::BY_KW | SyntaxKind::QED_KW => {
                    Some((SemanticTokenType::Keyword, 0))
                }

                // Proof helper keywords
                SyntaxKind::HAVE_KW
                | SyntaxKind::SHOW_KW
                | SyntaxKind::SUFFICES_KW
                | SyntaxKind::OBTAIN_KW
                | SyntaxKind::CALC_KW => Some((SemanticTokenType::Keyword, 0)),

                // Tactics - highlighted as keywords
                SyntaxKind::AUTO_KW
                | SyntaxKind::SIMP_KW
                | SyntaxKind::RING_KW
                | SyntaxKind::FIELD_KW
                | SyntaxKind::OMEGA_KW
                | SyntaxKind::BLAST_KW
                | SyntaxKind::SMT_KW
                | SyntaxKind::INDUCTION_KW
                | SyntaxKind::CASES_KW
                | SyntaxKind::TRIVIAL_KW
                | SyntaxKind::ASSUMPTION_KW
                | SyntaxKind::CONTRADICTION_KW => Some((SemanticTokenType::Keyword, 0)),

                // Quantifiers
                SyntaxKind::FORALL_KW | SyntaxKind::EXISTS_KW => {
                    Some((SemanticTokenType::Keyword, 0))
                }

                // Context system keywords
                SyntaxKind::USING_KW | SyntaxKind::CONTEXT_KW | SyntaxKind::PROVIDE_KW => {
                    Some((SemanticTokenType::Keyword, 0))
                }

                // Meta/quote keywords - with static modifier to indicate compile-time
                SyntaxKind::META_KW | SyntaxKind::QUOTE_KW | SyntaxKind::LIFT_KW => Some((
                    SemanticTokenType::Keyword,
                    1 << SemanticTokenModifier::Static as u32,
                )),

                // Checked keyword in reference context
                SyntaxKind::CHECKED_KW => Some((
                    SemanticTokenType::Modifier,
                    1 << SemanticTokenModifier::Checked as u32,
                )),

                // Unsafe keyword - modifier with unsafe flag
                SyntaxKind::UNSAFE_KW => Some((
                    SemanticTokenType::Modifier,
                    1 << SemanticTokenModifier::Unsafe as u32,
                )),

                // Async/spawn keywords
                SyntaxKind::SPAWN_KW | SyntaxKind::NURSERY_KW | SyntaxKind::SELECT_KW => Some((
                    SemanticTokenType::Keyword,
                    1 << SemanticTokenModifier::Async as u32,
                )),

                // Error handling keywords
                SyntaxKind::RECOVER_KW | SyntaxKind::THROWS_KW => {
                    Some((SemanticTokenType::Keyword, 0))
                }

                // Defer keywords
                SyntaxKind::DEFER_KW | SyntaxKind::ERRDEFER_KW => {
                    Some((SemanticTokenType::Keyword, 0))
                }

                // Verification constraint keywords
                SyntaxKind::REQUIRES_KW
                | SyntaxKind::ENSURES_KW
                | SyntaxKind::INVARIANT_KW
                | SyntaxKind::DECREASES_KW => Some((SemanticTokenType::Keyword, 0)),

                _ => Some((SemanticTokenType::Keyword, 0)),
            };
        }

        // Literals
        match kind {
            SyntaxKind::INT_LITERAL | SyntaxKind::FLOAT_LITERAL | SyntaxKind::HEX_COLOR => {
                return Some((SemanticTokenType::Number, 0));
            }
            SyntaxKind::STRING_LITERAL
            | SyntaxKind::CHAR_LITERAL
            | SyntaxKind::INTERPOLATED_STRING
            | SyntaxKind::TAGGED_LITERAL => return Some((SemanticTokenType::String, 0)),
            SyntaxKind::TRUE_KW | SyntaxKind::FALSE_KW => {
                return Some((SemanticTokenType::Keyword, 0));
            }
            _ => {}
        }

        // Operators
        if kind.is_punct() {
            // Attribute @ gets special treatment
            if kind == SyntaxKind::AT {
                return Some((SemanticTokenType::Decorator, 0));
            }
            return Some((SemanticTokenType::Operator, 0));
        }

        // Identifier classification based on context
        if kind == SyntaxKind::IDENT {
            return self.classify_identifier(token, parent_kind, context);
        }

        None
    }

    /// Classify an identifier based on context.
    fn classify_identifier(
        &self,
        _token: &SyntaxToken,
        parent_kind: SyntaxKind,
        context: Option<NodeContext>,
    ) -> Option<(SemanticTokenType, u32)> {
        // Check if this is the "defining" identifier in a definition
        // by looking at where it appears in the parent node

        match context {
            Some(NodeContext::FunctionDef) => {
                // If this is the first IDENT in FN_DEF, it's the function name
                if parent_kind == SyntaxKind::FN_DEF {
                    return Some((
                        SemanticTokenType::Function,
                        (1 << SemanticTokenModifier::Declaration as u32)
                            | (1 << SemanticTokenModifier::Definition as u32),
                    ));
                }
            }

            Some(NodeContext::TypeDef) => {
                if parent_kind == SyntaxKind::TYPE_DEF {
                    return Some((
                        SemanticTokenType::Type,
                        (1 << SemanticTokenModifier::Declaration as u32)
                            | (1 << SemanticTokenModifier::Definition as u32),
                    ));
                }
            }

            Some(NodeContext::ProtocolDef) => {
                if parent_kind == SyntaxKind::PROTOCOL_DEF {
                    return Some((
                        SemanticTokenType::Interface,
                        (1 << SemanticTokenModifier::Declaration as u32)
                            | (1 << SemanticTokenModifier::Definition as u32),
                    ));
                }
            }

            Some(NodeContext::Parameter) => {
                return Some((
                    SemanticTokenType::Parameter,
                    1 << SemanticTokenModifier::Declaration as u32,
                ));
            }

            Some(NodeContext::TypeParam) => {
                return Some((
                    SemanticTokenType::TypeParameter,
                    1 << SemanticTokenModifier::Declaration as u32,
                ));
            }

            Some(NodeContext::LetBinding) => {
                if parent_kind == SyntaxKind::LET_STMT || parent_kind == SyntaxKind::IDENT_PAT {
                    return Some((
                        SemanticTokenType::Variable,
                        1 << SemanticTokenModifier::Declaration as u32,
                    ));
                }
            }

            Some(NodeContext::CallExpr) => {
                // First identifier in call expression is the function name
                if parent_kind == SyntaxKind::CALL_EXPR || parent_kind == SyntaxKind::PATH_EXPR {
                    return Some((SemanticTokenType::Function, 0));
                }
            }

            Some(NodeContext::MethodCallExpr) => {
                // The identifier after the dot
                return Some((SemanticTokenType::Method, 0));
            }

            Some(NodeContext::FieldAccess) => {
                return Some((SemanticTokenType::Property, 0));
            }

            Some(NodeContext::TypePath) => {
                return Some((SemanticTokenType::Type, 0));
            }

            Some(NodeContext::Attribute) => {
                return Some((SemanticTokenType::Decorator, 0));
            }

            Some(NodeContext::ConstDef) => {
                if parent_kind == SyntaxKind::CONST_DEF {
                    return Some((
                        SemanticTokenType::Variable,
                        (1 << SemanticTokenModifier::Declaration as u32)
                            | (1 << SemanticTokenModifier::Readonly as u32),
                    ));
                }
            }

            Some(NodeContext::StaticDef) => {
                if parent_kind == SyntaxKind::STATIC_DEF {
                    return Some((
                        SemanticTokenType::Variable,
                        (1 << SemanticTokenModifier::Declaration as u32)
                            | (1 << SemanticTokenModifier::Static as u32),
                    ));
                }
            }

            Some(NodeContext::ModuleDef) => {
                if parent_kind == SyntaxKind::MODULE_DEF {
                    return Some((
                        SemanticTokenType::Namespace,
                        1 << SemanticTokenModifier::Declaration as u32,
                    ));
                }
            }

            Some(NodeContext::MacroDef) => {
                if parent_kind == SyntaxKind::META_DEF {
                    return Some((
                        SemanticTokenType::Macro,
                        1 << SemanticTokenModifier::Declaration as u32,
                    ));
                }
            }

            Some(NodeContext::FieldDef) => {
                return Some((
                    SemanticTokenType::Property,
                    1 << SemanticTokenModifier::Declaration as u32,
                ));
            }

            Some(NodeContext::VariantDef) => {
                return Some((
                    SemanticTokenType::EnumMember,
                    1 << SemanticTokenModifier::Declaration as u32,
                ));
            }

            Some(NodeContext::MatchArm) | Some(NodeContext::ForLoop) => {
                // Pattern binding
                if parent_kind == SyntaxKind::IDENT_PAT {
                    return Some((
                        SemanticTokenType::Variable,
                        1 << SemanticTokenModifier::Declaration as u32,
                    ));
                }
            }

            _ => {}
        }

        // Default to variable
        Some((SemanticTokenType::Variable, 0))
    }

    /// Convert absolute byte-offset tokens to LSP UTF-16 delta-encoded tokens.
    fn to_relative_tokens(
        &self,
        tokens: &[RawSemanticToken],
        line_index: &LineIndex<'_>,
        range_filter: Option<Range>,
    ) -> Vec<SemanticToken> {
        let mut result = Vec::new();
        let mut prev_line = 0u32;
        let mut prev_char = 0u32;

        for token in tokens {
            for (pos, utf16_len) in line_index.split_token_segments(token.start, token.len) {
                if let Some(range) = range_filter {
                    if pos.line < range.start.line || pos.line > range.end.line {
                        continue;
                    }
                }

                let line = pos.line;
                let character = pos.character;

                let delta_line = line.saturating_sub(prev_line);
                let delta_start = if delta_line == 0 {
                    character.saturating_sub(prev_char)
                } else {
                    character
                };

                result.push(SemanticToken {
                    delta_line,
                    delta_start,
                    length: utf16_len,
                    token_type: token.token_type,
                    token_modifiers_bitset: token.modifiers,
                });

                prev_line = line;
                prev_char = character;
            }
        }

        result
    }
}

impl Default for SemanticTokenProvider {
    fn default() -> Self {
        Self::new()
    }
}

// ==================== Context Tracking ====================

/// Context for semantic token classification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NodeContext {
    FunctionDef,
    TypeDef,
    ProtocolDef,
    ImplBlock,
    ParamList,
    Parameter,
    GenericParams,
    TypeParam,
    LetBinding,
    CallExpr,
    MethodCallExpr,
    FieldAccess,
    TypePath,
    Attribute,
    ConstDef,
    StaticDef,
    ModuleDef,
    MacroDef,
    FieldDef,
    VariantDef,
    AsyncExpr,
    MatchArm,
    ForLoop,
    // Proof constructs
    TheoremDef,
    LemmaDef,
    AxiomDef,
    CorollaryDef,
    ProofBlock,
    CalcChain,
    // Context system
    ContextDef,
    UsingClause,
    ProvideStmt,
    // Reference type context
    ReferenceType,
}

// ==================== Internal Types ====================

/// Raw semantic token with absolute positions.
struct RawSemanticToken {
    start: u32,
    len: u32,
    token_type: u32,
    modifiers: u32,
}

/// Line index for LSP UTF-16 position and token length calculations.
struct LineIndex<'a> {
    text: &'a str,
    line_starts: Vec<u32>,
}

impl<'a> LineIndex<'a> {
    fn new(text: &'a str) -> Self {
        let mut line_starts = vec![0];
        for (i, c) in text.char_indices() {
            if c == '\n' {
                line_starts.push((i + 1) as u32);
            }
        }
        Self { text, line_starts }
    }

    fn clamp_boundary(&self, offset: u32) -> usize {
        let mut end = (offset as usize).min(self.text.len());
        while end > 0 && !self.text.is_char_boundary(end) {
            end -= 1;
        }
        end
    }

    fn position_at(&self, offset: u32) -> Position {
        let offset_usize = self.clamp_boundary(offset);
        let line = self
            .line_starts
            .binary_search(&(offset_usize as u32))
            .unwrap_or_else(|i| i.saturating_sub(1));
        let line_start = self.line_starts[line] as usize;
        let character: u32 = self.text[line_start..offset_usize]
            .chars()
            .filter(|&c| c != '\r' && c != '\n')
            .map(|c| c.len_utf16() as u32)
            .sum();
        Position {
            line: line as u32,
            character,
        }
    }

    /// Split a UTF-8 byte span into single-line `(LSP UTF-16 Position, UTF-16 length)` segments.
    fn split_token_segments(&self, start: u32, byte_len: u32) -> Vec<(Position, u32)> {
        let s = self.clamp_boundary(start);
        let e = self.clamp_boundary(start.saturating_add(byte_len));
        if s >= e {
            return Vec::new();
        }
        let slice = &self.text[s..e];
        if !slice.contains('\n') {
            let len: u32 = slice
                .chars()
                .filter(|&c| c != '\r')
                .map(|c| c.len_utf16() as u32)
                .sum();
            if len == 0 {
                return Vec::new();
            }
            return vec![(self.position_at(s as u32), len)];
        }

        let mut segments = Vec::new();
        let mut seg_start = s;
        for (rel_idx, ch) in slice.char_indices() {
            if ch == '\n' {
                let seg_end = s + rel_idx;
                let seg_len: u32 = self.text[seg_start..seg_end]
                    .chars()
                    .filter(|&c| c != '\r')
                    .map(|c| c.len_utf16() as u32)
                    .sum();
                if seg_len > 0 {
                    segments.push((self.position_at(seg_start as u32), seg_len));
                }
                seg_start = seg_end + 1;
            }
        }
        if seg_start < e {
            let seg_len: u32 = self.text[seg_start..e]
                .chars()
                .filter(|&c| c != '\r')
                .map(|c| c.len_utf16() as u32)
                .sum();
            if seg_len > 0 {
                segments.push((self.position_at(seg_start as u32), seg_len));
            }
        }
        segments
    }
}

// ==================== Public Range Filtering ====================

/// Filter semantic tokens to only include those within the specified range.
/// Used by backend.rs for range-based semantic token requests.
pub fn filter_tokens_by_range(data: &[SemanticToken], range: &Range) -> Vec<SemanticToken> {
    let mut result = Vec::new();
    let mut current_line = 0u32;
    let mut prev_line_in_range = 0u32;
    let mut first_in_range = true;

    for token in data {
        // Update current position based on delta encoding
        current_line += token.delta_line;

        // Check if token is within the requested range
        let in_range = current_line >= range.start.line && current_line <= range.end.line;

        if in_range {
            if first_in_range {
                // First token in range - use absolute position relative to range start
                result.push(SemanticToken {
                    delta_line: current_line - range.start.line,
                    delta_start: token.delta_start,
                    length: token.length,
                    token_type: token.token_type,
                    token_modifiers_bitset: token.token_modifiers_bitset,
                });
                prev_line_in_range = current_line;
                first_in_range = false;
            } else {
                // Subsequent tokens - recalculate deltas relative to previous in-range token
                let new_delta_line = current_line - prev_line_in_range;

                result.push(SemanticToken {
                    delta_line: new_delta_line,
                    delta_start: token.delta_start,
                    length: token.length,
                    token_type: token.token_type,
                    token_modifiers_bitset: token.token_modifiers_bitset,
                });
                prev_line_in_range = current_line;
            }
        }
    }

    result
}

// ==================== Tests ====================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_semantic_token_legend() {
        let legend = SemanticTokenProvider::legend();
        assert!(!legend.token_types.is_empty());
        assert!(!legend.token_modifiers.is_empty());
    }

    #[test]
    fn test_compute_tokens() {
        let source = "fn foo() { let x = 1; }";
        let provider = SemanticTokenProvider::new();
        let result = provider.compute(source, FileId::new(0));

        match result {
            SemanticTokensResult::Tokens(tokens) => {
                assert!(!tokens.data.is_empty());
            }
            _ => panic!("Expected tokens"),
        }
    }

    #[test]
    fn test_compute_range() {
        let source = "fn foo() {\n    let x = 1;\n    let y = 2;\n}";
        let provider = SemanticTokenProvider::new();
        let range = Range {
            start: Position {
                line: 1,
                character: 0,
            },
            end: Position {
                line: 1,
                character: 100,
            },
        };
        let result = provider.compute_range(source, FileId::new(0), range);

        match result {
            SemanticTokensResult::Tokens(tokens) => {
                // Should have tokens from line 1 only
                for token in &tokens.data {
                    // All delta_lines should be relative to line 1
                    assert!(token.delta_line == 0 || tokens.data[0].delta_line <= 1);
                }
            }
            _ => panic!("Expected tokens"),
        }
    }

    #[test]
    fn test_line_index() {
        let text = "line1\nline2\nline3";
        let index = LineIndex::new(text);

        let pos = index.position_at(0);
        assert_eq!(pos.line, 0);
        assert_eq!(pos.character, 0);

        let pos = index.position_at(6);
        assert_eq!(pos.line, 1);
        assert_eq!(pos.character, 0);

        let pos = index.position_at(8);
        assert_eq!(pos.line, 1);
        assert_eq!(pos.character, 2);
    }

    #[test]
    fn test_filter_tokens_by_range() {
        let tokens = vec![
            SemanticToken {
                delta_line: 0,
                delta_start: 0,
                length: 2,
                token_type: SemanticTokenType::Keyword as u32,
                token_modifiers_bitset: 0,
            },
            SemanticToken {
                delta_line: 1,
                delta_start: 4,
                length: 4,
                token_type: SemanticTokenType::Function as u32,
                token_modifiers_bitset: 0,
            },
            SemanticToken {
                delta_line: 1,
                delta_start: 0,
                length: 6,
                token_type: SemanticTokenType::Keyword as u32,
                token_modifiers_bitset: 0,
            },
        ];

        // Filter to only line 1
        let range = Range {
            start: Position {
                line: 1,
                character: 0,
            },
            end: Position {
                line: 1,
                character: 100,
            },
        };

        let filtered = filter_tokens_by_range(&tokens, &range);
        assert_eq!(filtered.len(), 1);
        assert_eq!(filtered[0].delta_line, 0); // Now relative to range start (line 1)
        assert_eq!(filtered[0].token_type, SemanticTokenType::Function as u32);
    }

    #[test]
    fn test_keyword_classification() {
        let source = "fn foo() {}";
        let provider = SemanticTokenProvider::new();
        let result = provider.compute(source, FileId::new(0));

        match result {
            SemanticTokensResult::Tokens(tokens) => {
                // First token should be "fn" keyword
                assert!(!tokens.data.is_empty());
                assert_eq!(tokens.data[0].token_type, SemanticTokenType::Keyword as u32);
            }
            _ => panic!("Expected tokens"),
        }
    }

    #[test]
    fn test_string_literal_classification() {
        let source = r#"let x = "hello";"#;
        let provider = SemanticTokenProvider::new();
        let result = provider.compute(source, FileId::new(0));

        match result {
            SemanticTokensResult::Tokens(tokens) => {
                // Should have a string token
                let has_string = tokens
                    .data
                    .iter()
                    .any(|t| t.token_type == SemanticTokenType::String as u32);
                assert!(has_string, "Should have string token");
            }
            _ => panic!("Expected tokens"),
        }
    }

    #[test]
    fn test_number_literal_classification() {
        let source = "let x = 42;";
        let provider = SemanticTokenProvider::new();
        let result = provider.compute(source, FileId::new(0));

        match result {
            SemanticTokensResult::Tokens(tokens) => {
                // Should have a number token
                let has_number = tokens
                    .data
                    .iter()
                    .any(|t| t.token_type == SemanticTokenType::Number as u32);
                assert!(has_number, "Should have number token");
            }
            _ => panic!("Expected tokens"),
        }
    }

    /// Decode LSP delta-encoded semantic tokens into `(line, col_utf16, len_utf16, type)` tuples.
    fn decode_tokens(tokens: &[SemanticToken]) -> Vec<(u32, u32, u32, u32)> {
        let mut out = Vec::with_capacity(tokens.len());
        let mut line = 0u32;
        let mut col = 0u32;
        for t in tokens {
            line += t.delta_line;
            col = if t.delta_line == 0 {
                col + t.delta_start
            } else {
                t.delta_start
            };
            out.push((line, col, t.length, t.token_type));
        }
        out
    }

    #[test]
    fn test_utf16_columns_and_lengths_after_unicode_math_comment() {
        // `/* λ → ≃ ∀ ∃ */` is 24 UTF-8 bytes, but 15 UTF-16 code units.
        // Followed by ` fn foo() {}`: `fn` starts at UTF-16 column 16, `foo` at 19.
        let source = "/* λ → ≃ ∀ ∃ */ fn foo() {}";
        let provider = SemanticTokenProvider::new();
        let SemanticTokensResult::Tokens(tokens) = provider.compute(source, FileId::new(0)) else {
            panic!("Expected semantic tokens");
        };
        let decoded = decode_tokens(&tokens.data);

        assert_eq!(
            decoded[0],
            (0, 0, 15, SemanticTokenType::Comment as u32),
            "comment length must be 15 UTF-16 units, not 24 UTF-8 bytes: {decoded:?}"
        );
        let fn_tok = decoded
            .iter()
            .find(|(_, _, _, ty)| *ty == SemanticTokenType::Keyword as u32)
            .expect("expected `fn` keyword token");
        assert_eq!(
            *fn_tok,
            (0, 16, 2, SemanticTokenType::Keyword as u32),
            "`fn` must start at UTF-16 column 16: {decoded:?}"
        );
        let foo_tok = decoded
            .iter()
            .find(|(_, _, _, ty)| *ty == SemanticTokenType::Function as u32)
            .expect("expected `foo` function token");
        assert_eq!(
            *foo_tok,
            (0, 19, 3, SemanticTokenType::Function as u32),
            "`foo` must start at UTF-16 column 19: {decoded:?}"
        );
    }

    #[test]
    fn test_utf16_surrogate_pairs_and_unicode_math_in_string() {
        // `"λ→≃∀∃😀"` has: `"` (1) + 5 BMP math chars (5) + `😀` (2 UTF-16 units) + `"` (1) = 9 UTF-16 units
        // (vs 20 UTF-8 bytes and 8 Rust chars).
        let source = "fn main() { let s = \"λ→≃∀∃😀\"; let y = 42; }";
        let provider = SemanticTokenProvider::new();
        let SemanticTokensResult::Tokens(tokens) = provider.compute(source, FileId::new(0)) else {
            panic!("Expected semantic tokens");
        };
        let decoded = decode_tokens(&tokens.data);

        let string_tok = decoded
            .iter()
            .find(|(_, _, _, ty)| *ty == SemanticTokenType::String as u32)
            .expect("expected string token");
        // Prefix `fn main() { let s = ` is 20 ASCII chars -> col 20, length 9 UTF-16 units.
        assert_eq!(
            *string_tok,
            (0, 20, 9, SemanticTokenType::String as u32),
            "string with BMP math + astral emoji must have UTF-16 length 9: {decoded:?}"
        );

        let num_tok = decoded
            .iter()
            .find(|(_, _, _, ty)| *ty == SemanticTokenType::Number as u32)
            .expect("expected number token `42`");
        // After `"λ→≃∀∃😀"` (col 20..29), `; let y = ` is 10 UTF-16 units -> `42` starts at col 39.
        assert_eq!(
            *num_tok,
            (0, 39, 2, SemanticTokenType::Number as u32),
            "`42` after astral emoji must start at UTF-16 column 39: {decoded:?}"
        );
    }

    #[test]
    fn test_utf16_non_ascii_identifiers_and_multiline_comment() {
        let source = "/* λ →\n≃ ∀ ∃ */\nfn main() { let λ = 1; let αβ = λ; }";
        let provider = SemanticTokenProvider::new();
        let SemanticTokensResult::Tokens(tokens) = provider.compute(source, FileId::new(0)) else {
            panic!("Expected semantic tokens");
        };
        let decoded = decode_tokens(&tokens.data);

        // Multiline block comment must emit one segment per line with exact UTF-16 lengths.
        assert_eq!(decoded[0], (0, 0, 6, SemanticTokenType::Comment as u32));
        assert_eq!(decoded[1], (1, 0, 8, SemanticTokenType::Comment as u32));

        // On line 2: `fn main() { let λ = 1; let αβ = λ; }`
        // `fn` at 0..2, `λ` at 16..17, `1` at 20..21, `αβ` at 27..29, `λ` at 32..33.
        let line2: Vec<_> = decoded.iter().copied().filter(|(l, _, _, _)| *l == 2).collect();
        let one_tok = line2
            .iter()
            .find(|(_, _, _, ty)| *ty == SemanticTokenType::Number as u32)
            .expect("expected number `1` on line 2");
        assert_eq!(
            *one_tok,
            (2, 20, 1, SemanticTokenType::Number as u32),
            "`1` after Unicode identifier `λ` must start at UTF-16 column 20: {line2:?}"
        );
    }

    #[test]
    fn test_line_index_utf16_with_unicode_and_crlf() {
        let text = "λ→😀x\r\n∀∃y";
        let index = LineIndex::new(text);

        // `λ` (2 bytes, 1 u16), `→` (3 bytes, 1 u16), `😀` (4 bytes, 2 u16), `x` at byte 9 -> u16 col 4.
        let x_byte = text.find('x').unwrap() as u32;
        assert_eq!(index.position_at(x_byte), Position::new(0, 4));

        // Line 1: `∀` (3 bytes, 1 u16), `∃` (3 bytes, 1 u16), `y` -> u16 col 2.
        let y_byte = text.find('y').unwrap() as u32;
        assert_eq!(index.position_at(y_byte), Position::new(1, 2));
    }
}
