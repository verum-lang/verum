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
use verum_common::{List, Maybe, Set};
use verum_parser::syntax_bridge::EventBasedParser;
use verum_syntax::{GreenChild, GreenNode, SyntaxKind};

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

/// Constructed only for an enabled latency trace. The parser owns its green
/// tree, so releasing it is separate work from classifying the tokens.
pub(crate) struct TokenTimings {
    last: std::time::Instant,
    pub snapshot_us: u64,
    pub parse_us: u64,
    pub classify_us: u64,
    pub release_us: u64,
    pub publish_us: u64,
}

impl TokenTimings {
    pub fn new(start: std::time::Instant) -> Self {
        Self { last: start, snapshot_us: 0, parse_us: 0, classify_us: 0, release_us: 0, publish_us: 0 }
    }

    pub fn lap_us(&mut self) -> u64 {
        let now = std::time::Instant::now();
        let elapsed = now - self.last;
        self.last = now;
        elapsed.as_micros() as u64
    }
}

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
        self.compute_tokens(source, file_id, None, None)
    }

    /// Compute intersecting tokens, encoded relative to the document start.
    pub fn compute_range(
        &self,
        source: &str,
        file_id: FileId,
        range: Range,
    ) -> SemanticTokensResult {
        self.compute_tokens(source, file_id, Some(range), None)
    }

    pub(crate) fn compute_tokens(
        &self,
        source: &str,
        file_id: FileId,
        range: Maybe<Range>,
        mut timings: Option<&mut TokenTimings>,
    ) -> SemanticTokensResult {
        let mut stream = TokenStream::new(range);
        if !range.is_some_and(|r| r.start >= r.end) {
            // LosslessParser builds this same green tree, then lowers it to an
            // AST. Highlighting only needs the tree, including incomplete edits.
            let parsed = EventBasedParser::new().parse(source, file_id);
            if let Some(t) = timings.as_mut() {
                t.parse_us = t.lap_us();
            }
            self.collect_tokens(&parsed.green, source, &mut stream);
            if let Some(t) = timings.as_mut() {
                t.classify_us = t.lap_us();
            }
            drop(parsed);
            if let Some(t) = timings {
                t.release_us = t.lap_us();
            }
        }
        SemanticTokensResult::Tokens(SemanticTokens {
            result_id: None,
            data: stream.data.into(),
        })
    }

    /// Green children are already in source order. Keep one frame per open
    /// node, with no recursive red-tree walk, per-token allocation or sort.
    fn collect_tokens(&self, root: &GreenNode, source: &str, stream: &mut TokenStream) {
        let mut stack = List::new();
        stack.push(Frame::new(root, None));
        let mut names = ProofNames::default();
        let mut index = LineIndex::new(source);
        let mut offset = 0;
        while let Some(frame) = stack.last_mut() {
            let Some(child) = frame.children.next() else {
                if is_proof_declaration(frame.kind) {
                    names.in_declaration = false;
                }
                stack.pop();
                continue;
            };
            let previous = frame.previous;
            if !child.kind().is_trivia() {
                frame.previous = Some(child.kind());
            }
            match child {
                GreenChild::Node(node) => {
                    if is_proof_declaration(node.kind()) {
                        names.enter(root);
                    }
                    let child_frame = Frame::new(node, frame.context);
                    stack.push(child_frame);
                }
                GreenChild::Token(token) => {
                    let role = if token.kind() == SyntaxKind::IDENT
                        && matches!(frame.context, Some(NodeContext::Proof))
                    {
                        Some(names.identifier(token.text(), previous, frame))
                    } else {
                        if token.kind() == SyntaxKind::IDENT
                            && frame.context == Some(NodeContext::Parameter)
                            && frame.kind == SyntaxKind::IDENT_PAT
                            && names.in_declaration
                        {
                            names.bound.insert(token.text());
                        }
                        self.classify_token_with_context(token.kind(), frame.kind, frame.context)
                    };
                    let Some((role, modifiers)) = role else {
                        offset += token.width();
                        continue;
                    };
                    // Split block comments and raw strings at every protocol
                    // line boundary. CRLF is one logical break with no token
                    // for either terminator or any empty intervening line.
                    for part in token.text().split_inclusive(['\r', '\n']) {
                        let body = part.trim_end_matches(['\r', '\n']);
                        if !body.is_empty() {
                            let start = index.position_at(offset);
                            if stream.range.is_some_and(|r| start >= r.end) {
                                return;
                            }
                            let end = index.position_at(offset + body.len() as u32);
                            stream.emit(
                                start,
                                end.character - start.character,
                                role as u32,
                                modifiers,
                            );
                        }
                        offset += part.len() as u32;
                    }
                }
            }
        }
    }

    /// Classify a syntax token with context information.
    fn classify_token_with_context(
        &self,
        kind: SyntaxKind,
        parent_kind: SyntaxKind,
        context: Option<NodeContext>,
    ) -> Option<(SemanticTokenType, u32)> {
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
            | SyntaxKind::BYTE_STRING_LITERAL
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
            return match kind {
                SyntaxKind::AT => Some((SemanticTokenType::Decorator, 0)),
                // Structural delimiters should retain the editor's bracket
                // pairing, nesting and separator styles.
                SyntaxKind::L_PAREN
                | SyntaxKind::R_PAREN
                | SyntaxKind::L_BRACKET
                | SyntaxKind::R_BRACKET
                | SyntaxKind::L_BRACE
                | SyntaxKind::R_BRACE
                | SyntaxKind::SEMICOLON
                | SyntaxKind::COMMA
                | SyntaxKind::COLON
                | SyntaxKind::COLON_COLON
                | SyntaxKind::DOT => None,
                _ => Some((SemanticTokenType::Operator, 0)),
            };
        }

        // Identifier classification based on context
        if kind == SyntaxKind::IDENT {
            return self.classify_identifier(parent_kind, context);
        }

        None
    }

    /// Classify an identifier based on context.
    fn classify_identifier(
        &self,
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

            Some(NodeContext::Parameter) if parent_kind == SyntaxKind::IDENT_PAT => {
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
                if parent_kind == SyntaxKind::CALL_EXPR {
                    return Some((SemanticTokenType::Function, 0));
                }
            }

            Some(NodeContext::MethodCallExpr) if parent_kind == SyntaxKind::METHOD_CALL_EXPR => {
                // The identifier after the dot
                return Some((SemanticTokenType::Method, 0));
            }

            Some(NodeContext::FieldAccess) if parent_kind == SyntaxKind::FIELD_EXPR => {
                return Some((SemanticTokenType::Property, 0));
            }

            Some(NodeContext::TypePath | NodeContext::ReferenceType) => {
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
    Proof,
    // Context system
    ContextDef,
    UsingClause,
    ProvideStmt,
    // Reference type context
    ReferenceType,
}

// ==================== Internal Types ====================

fn is_proof_declaration(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::THEOREM_DEF
            | SyntaxKind::LEMMA_DEF
            | SyntaxKind::AXIOM_DEF
            | SyntaxKind::COROLLARY_DEF
    )
}

/// The IDE tree preserves the proposition and proof as a flat sequence of
/// semantic siblings. Resolve only the names we can identify from this tree.
/// Borrow the lexemes and build the document's type index once, on demand.
#[derive(Default)]
struct ProofNames<'a> {
    types: Maybe<Set<&'a str>>,
    bound: Set<&'a str>,
    in_declaration: bool,
}

impl<'a> ProofNames<'a> {
    fn enter(&mut self, root: &'a GreenNode) {
        self.in_declaration = true;
        self.bound.clear();
        self.types.get_or_insert_with(|| {
            root.children()
                .iter()
                .filter_map(GreenChild::as_node)
                .filter(|node| node.kind() == SyntaxKind::TYPE_DEF)
                .filter_map(|node| {
                    node.children()
                        .iter()
                        .filter_map(GreenChild::as_token)
                        .find(|token| token.kind() == SyntaxKind::IDENT)
                        .map(|token| token.text())
                })
                .collect()
        });
    }

    fn identifier(
        &mut self,
        text: &'a str,
        previous: Maybe<SyntaxKind>,
        frame: &Frame<'_>,
    ) -> (SemanticTokenType, u32) {
        use self::SemanticTokenType as Role;
        use SyntaxKind as K;
        let declaration = 1 << SemanticTokenModifier::Declaration as u32;
        match previous {
            Some(K::THEOREM_KW | K::LEMMA_KW | K::COROLLARY_KW) => (
                Role::Function,
                declaration | (1 << SemanticTokenModifier::Definition as u32),
            ),
            Some(K::AXIOM_KW) => (Role::Function, declaration),
            Some(K::HAVE_KW | K::LET_KW) => {
                self.bound.insert(text);
                (Role::Variable, declaration)
            }
            Some(K::BY_KW) if matches!(text, "reflexivity" | "refl") => (Role::Keyword, 0),
            Some(K::BY_KW) => (Role::Function, 0),
            _ => {
                let call = frame
                    .children
                    .as_slice()
                    .iter()
                    .map(GreenChild::kind)
                    .find(|kind| !kind.is_trivia())
                    == Some(K::L_PAREN);
                let role = match (previous, call) {
                    (Some(K::DOT), true) => Role::Method,
                    (Some(K::DOT), false) => Role::Property,
                    (_, true) => Role::Function,
                    _ if self
                        .types
                        .as_ref()
                        .is_some_and(|types| types.contains(&text))
                        && !self.bound.contains(&text) =>
                    {
                        Role::Type
                    }
                    _ => Role::Variable,
                };
                (role, 0)
            }
        }
    }
}

/// An iterator borrows the immutable tree. Stack space is bounded by tree depth.
struct Frame<'a> {
    children: std::slice::Iter<'a, GreenChild>,
    kind: SyntaxKind,
    context: Maybe<NodeContext>,
    previous: Maybe<SyntaxKind>,
}

impl<'a> Frame<'a> {
    fn new(node: &'a GreenNode, inherited: Maybe<NodeContext>) -> Self {
        let context = match node.kind() {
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
            SyntaxKind::PATH_TYPE | SyntaxKind::FUNCTION_TYPE => Some(NodeContext::TypePath),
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
            kind if is_proof_declaration(kind) => Some(NodeContext::Proof),
            SyntaxKind::PROOF_BLOCK | SyntaxKind::CALC_BLOCK => Some(NodeContext::Proof),
            // Context system
            SyntaxKind::CONTEXT_DEF => Some(NodeContext::ContextDef),
            // An argument is its own expression, not the callee.
            SyntaxKind::ARG_LIST => None,
            _ => inherited,
        };

        Self {
            children: node.children().iter(),
            kind: node.kind(),
            context,
            previous: None,
        }
    }
}

/// Emit non-overlapping tokens in source order. A range includes whole
/// tokens that intersect its half-open interval, even if it starts in one.
struct TokenStream {
    previous: Position,
    range: Maybe<Range>,
    data: List<SemanticToken>,
}

impl TokenStream {
    fn new(range: Maybe<Range>) -> Self {
        Self {
            previous: Position::default(),
            range,
            data: List::new(),
        }
    }

    fn emit(&mut self, start: Position, length: u32, token_type: u32, token_modifiers_bitset: u32) {
        if let Some(range) = self.range {
            let end = Position::new(start.line, start.character + length);
            if start >= range.end || end <= range.start || range.start >= range.end {
                return;
            }
        }
        let delta_line = start.line - self.previous.line;
        let delta_start = if delta_line == 0 {
            start.character - self.previous.character
        } else {
            start.character
        };
        self.data.push(SemanticToken {
            delta_line,
            delta_start,
            length,
            token_type,
            token_modifiers_bitset,
        });
        self.previous = start;
    }
}

/// Source-order UTF-16 cursor. Recounting the whole line at every token
/// made tokenization on long generated lines quadratic.
struct LineIndex<'a> {
    text: &'a str,
    offset: usize,
    position: Position,
}

impl<'a> LineIndex<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            offset: 0,
            position: Position::default(),
        }
    }

    fn position_at(&mut self, offset: u32) -> Position {
        let end = offset as usize;
        for (i, c) in self.text[self.offset..end].char_indices() {
            match c {
                '\r' if self.text.as_bytes().get(self.offset + i + 1) == Some(&b'\n') => {}
                '\r' | '\n' => {
                    self.position.line += 1;
                    self.position.character = 0;
                }
                _ => self.position.character += c.len_utf16() as u32,
            }
        }
        self.offset = end;
        self.position
    }
}

/// Filter an existing full response, keeping its document-relative origin.
pub fn filter_tokens_by_range(data: &[SemanticToken], range: &Range) -> Vec<SemanticToken> {
    let mut stream = TokenStream::new(Some(*range));
    let mut start = Position::default();
    for token in data {
        if token.delta_line != 0 {
            start.line += token.delta_line;
            start.character = 0;
        }
        start.character += token.delta_start;
        if start >= range.end {
            break;
        }
        stream.emit(
            start,
            token.length,
            token.token_type,
            token.token_modifiers_bitset,
        );
    }
    stream.data.into()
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
                assert_eq!(tokens.data[0].delta_line, 1);
                assert!(tokens.data[1..].iter().all(|token| token.delta_line == 0));
            }
            _ => panic!("Expected tokens"),
        }
    }

    #[test]
    fn test_line_index() {
        let text = "line1\nline2\nline3";
        let mut index = LineIndex::new(text);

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
        assert_eq!(filtered[0].delta_line, 1); // First token is relative to the document origin.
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
        let line2: Vec<_> = decoded
            .iter()
            .copied()
            .filter(|(l, _, _, _)| *l == 2)
            .collect();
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
        let mut index = LineIndex::new(text);

        // `λ` (2 bytes, 1 u16), `→` (3 bytes, 1 u16), `😀` (4 bytes, 2 u16), `x` at byte 9 -> u16 col 4.
        let x_byte = text.find('x').unwrap() as u32;
        assert_eq!(index.position_at(x_byte), Position::new(0, 4));

        // Line 1: `∀` (3 bytes, 1 u16), `∃` (3 bytes, 1 u16), `y` -> u16 col 2.
        let y_byte = text.find('y').unwrap() as u32;
        assert_eq!(index.position_at(y_byte), Position::new(1, 2));
    }
}
