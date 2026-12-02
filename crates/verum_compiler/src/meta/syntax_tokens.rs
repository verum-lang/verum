//! Staged quotation of compiler-owned syntax nodes.

use super::{ConstValue, MetaContext, MetaError};
use crate::quote::ToTokens;
use verum_ast::Span;
use verum_ast::expr::{ExprKind, TokenTree};
use verum_common::{List, Text};
use verum_fast_parser::{FastParser, RecursiveParser};
use verum_lexer::{Lexer, Token, TokenKind};

pub(super) fn mirror(value: &ConstValue) -> Option<&'static str> {
    match value {
        ConstValue::Expr(_) => Some("MetaExpr"),
        ConstValue::Type(_) => Some("Type"),
        ConstValue::Item(_) => Some("Item"),
        ConstValue::Pattern(_) => Some("Pattern"),
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub(crate) enum SyntaxSources {
    Pipeline(crate::session::SyntaxSourceLookup),
    Common(std::sync::Arc<[crate::api::SourceFile]>),
}

impl SyntaxSources {
    fn snippet(&self, span: Span) -> Option<Text> {
        match self {
            Self::Pipeline(sources) => sources.snippet(span),
            Self::Common(sources) => sources
                .get(span.file_id.raw() as usize)?
                .content
                .as_str()
                .get(span.start as usize..span.end as usize)
                .map(Text::from),
        }
    }
}

/// The span can still name source after a transform changes its node. Use that
/// spelling only when parsing the entire span reproduces the supplied syntax.
fn is_source_of(value: &ConstValue, tokens: &List<Token>, span: Span) -> bool {
    let parser = FastParser::new();
    match value {
        ConstValue::Expr(node) => parser
            .parse_expr_tokens(tokens)
            .is_ok_and(|parsed| parsed.kind == node.kind),
        ConstValue::Type(node) => parser
            .parse_type_tokens(tokens)
            .is_ok_and(|parsed| parsed.kind == node.kind),
        ConstValue::Item(node) => parser
            .parse_item_tokens(tokens)
            .is_ok_and(|parsed| &parsed == node),
        ConstValue::Pattern(node) => {
            let mut parser = RecursiveParser::new(tokens.as_slice(), span.file_id);
            parser
                .parse_pattern()
                .is_ok_and(|parsed| parsed.kind == node.kind)
                && parser.errors.is_empty()
                && parser.stream.at_end()
        }
        _ => false,
    }
}

impl MetaContext {
    pub(super) fn syntax_token_trees(
        &self,
        value: &ConstValue,
    ) -> Result<List<TokenTree>, MetaError> {
        let span = match value {
            ConstValue::Expr(node) => node.span,
            ConstValue::Type(node) => node.span,
            ConstValue::Item(node) => node.span,
            ConstValue::Pattern(node) => node.span,
            _ => {
                return Err(MetaError::InvalidQuoteSyntax {
                    message: "expected a syntax node".into(),
                });
            }
        };
        let snippet = self
            .source_map
            .get(&span.file_id.raw())
            .and_then(|source| source.as_str().get(span.start as usize..span.end as usize))
            .map(Text::from)
            .or_else(|| self.syntax_sources.as_ref()?.snippet(span));
        let source = snippet.as_ref().and_then(|text| {
            let tokens = Lexer::new_at(text.as_str(), span.file_id, span.start)
                .tokenize()
                .ok()?;
            is_source_of(value, &tokens, span).then_some((text, tokens))
        });
        let mut frame = List::new();
        frame.push(Token::new(TokenKind::QuoteKeyword, span));
        frame.push(Token::new(TokenKind::LBrace, span));
        if let Some((_, tokens)) = &source {
            frame.extend(
                tokens
                    .iter()
                    .filter(|token| token.kind != TokenKind::Eof)
                    .cloned(),
            );
        } else {
            let generated = match value {
                ConstValue::Expr(node) => node.into_token_stream(),
                ConstValue::Type(node) => node.into_token_stream(),
                ConstValue::Item(node) => node.into_token_stream(),
                ConstValue::Pattern(node) => node.into_token_stream(),
                _ => unreachable!("syntax kind identified above"),
            };
            frame.extend(generated.tokens().iter().cloned());
        }
        frame.push(Token::new(TokenKind::RBrace, span));
        let expression = FastParser::new()
            .parse_expr_tokens(&frame)
            .map_err(|message| MetaError::InvalidQuoteSyntax { message })?;
        let ExprKind::Quote { mut tokens, .. } = expression.kind else {
            return Err(MetaError::InvalidQuoteSyntax {
                message: "expected a quoted token tree".into(),
            });
        };
        if let Some((source, _)) = source {
            // Parser-normalized strings and numbers may have lost their escapes
            // or radix. The verified source provides the original lexemes.
            let mut work: List<_> = tokens.iter_mut().collect();
            while let Some(tree) = work.pop() {
                match tree {
                    TokenTree::Token(token) => {
                        if let Some(text) = source.as_str().get(
                            (token.span.start - span.start) as usize
                                ..(token.span.end - span.start) as usize,
                        ) {
                            token.text = Text::from(text);
                        }
                    }
                    TokenTree::Group { tokens, .. } => work.extend(tokens.iter_mut()),
                }
            }
        }
        Ok(tokens)
    }
}
