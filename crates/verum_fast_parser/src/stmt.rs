//! Statement parser for Verum using hand-written recursive descent.
//!
//! This module implements parsing for all statement forms:
//! - Let bindings: `let x = expr`, `let mut x: Type = expr`
//! - Let-else: `let Some(x) = opt else { return }`
//! - Expression statements: `expr;` or `expr` (tail position)
//! - Defer statements: `defer { cleanup() }`
//! - Provide statements: `provide ContextName = expr;`
//! - Empty statements: `;`

use verum_ast::{Attribute, Block, Expr, ExprKind, Pattern, Span, Stmt, StmtKind, Type};
use verum_common::{Heap, List, Maybe, Text};
use verum_lexer::{Token, TokenKind};

use crate::error::{ParseError, ParseErrorKind};
use crate::parser::{ParseResult, RecursiveParser};

pub(crate) enum BraceOutcome {
    Block(Block),
    Expr(Expr),
}

enum BlockFrameWrapper {
    /// Root of `parse_block()` (always produces `Block`).
    RootBlock,
    /// Root of `parse_brace_expr()` (produces `Expr`: `Block`, `MapLiteral`, `MapComprehension`, or `SetLiteral`).
    RootExpr,
    /// Nested `{ ... }` inside a block (may convert to Map/Set if first expr is followed by `:` or `,`).
    PlainBlock,
    /// `ghost { ... }` inside a block.
    GhostBlock,
    /// `unsafe { ... }` inside a block.
    UnsafeBlock,
    /// `async [move] { ... }` inside a block.
    AsyncBlock,
    /// `meta { ... }` inside a block.
    MetaBlock,
}

struct BlockFrame {
    open_brace_span: Span,
    expr_start_span: Span,
    expr_start_pos: usize,
    attributes: Vec<Attribute>,
    can_be_map_or_set: bool,
    wrapper: BlockFrameWrapper,
    stmts: Vec<Stmt>,
    tail_expr: Maybe<Heap<Expr>>,
}

enum BlockStmtStep {
    Continue,
    SetTailExpr(Heap<Expr>),
    Abort(Box<ParseError>),
}

// ============================================================================
// Hand-written Recursive Descent API
// ============================================================================

impl<'a> RecursiveParser<'a> {
    /// Parse a single statement.
    ///
    /// Statements include:
    /// - Let bindings (including let-else)
    /// - Expression statements
    /// - Defer statements
    /// - Provide statements
    /// - Empty statements (just semicolon)
    pub fn parse_stmt(&mut self) -> ParseResult<Stmt> {
        let start_pos = self.stream.position();

        // E048: Empty statement (standalone semicolon) is not allowed
        if self.stream.check(&TokenKind::Semicolon) {
            return self.err_empty_stmt();
        }

        if self.stream.check(&TokenKind::At) && self.looks_like_macro_call_not_attribute() {
            return self.parse_expr_stmt();
        }

        let mut attributes = self.parse_attributes()?;
        let mut stmt = self.parse_stmt_dispatch(start_pos, &mut attributes)?;
        if !attributes.is_empty() {
            stmt.attributes = attributes;
        }
        Ok(stmt)
    }

    fn err_empty_stmt(&self) -> ParseResult<Stmt> {
        let span = self.stream.current_span();
        Err(ParseError::invalid_syntax(
            "empty statement (standalone `;`) is not allowed; remove the extra semicolon",
            span,
        ))
    }

    fn parse_stmt_dispatch(
        &mut self,
        start_pos: usize,
        attributes: &mut Vec<Attribute>,
    ) -> ParseResult<Stmt> {
        if self.stream.check(&TokenKind::Let) {
            if self.looks_like_let_else() {
                return self.parse_let_else_stmt();
            }
            return self.parse_let_stmt();
        }
        if self.stream.check(&TokenKind::Defer) {
            return self.parse_defer_stmt();
        }
        if self.stream.check(&TokenKind::Errdefer) {
            return self.parse_errdefer_stmt();
        }
        if self.stream.check(&TokenKind::Provide) {
            return self.parse_provide_stmt();
        }
        if self.is_local_item_stmt_start() {
            return self.parse_local_item_stmt(attributes);
        }
        if self.stream.check(&TokenKind::Invariant) || self.stream.check(&TokenKind::Decreases) {
            return self.parse_loop_annotation_stmt(start_pos);
        }
        if self.stream.check(&TokenKind::For)
            || self.stream.check(&TokenKind::While)
            || self.stream.check(&TokenKind::Loop)
        {
            return self.parse_control_flow_loop_stmt();
        }
        if let Some(TokenKind::Ident(name)) = self.stream.peek_kind() {
            if name.as_str() == "ghost" {
                return self.parse_ghost_stmt(start_pos);
            }
        }
        self.parse_expr_stmt()
    }

    fn is_local_item_stmt_start(&self) -> bool {
        self.stream.check(&TokenKind::Type)
            || self.stream.check(&TokenKind::Fn)
            || self.stream.check(&TokenKind::Const)
            || self.stream.check(&TokenKind::Mount)
            || self.stream.check(&TokenKind::Static)
            || self.stream.check(&TokenKind::Implement)
            || self.stream.check(&TokenKind::Context)
            || (self.stream.check(&TokenKind::Async)
                && matches!(
                    self.stream.peek_nth_kind(1),
                    Some(TokenKind::Fn) | Some(TokenKind::Context)
                ))
            || self.stream.check(&TokenKind::Pure)
            || (self.stream.check(&TokenKind::Meta)
                && matches!(
                    self.stream.peek_nth_kind(1),
                    Some(TokenKind::Fn) | Some(TokenKind::Async)
                ))
            || self.stream.check(&TokenKind::Extern)
            || (self.stream.check(&TokenKind::Unsafe)
                && self.stream.peek_nth_kind(1) == Some(&TokenKind::Fn))
    }

    fn parse_local_item_stmt(&mut self, attributes: &mut Vec<Attribute>) -> ParseResult<Stmt> {
        let mut item = self.parse_item()?;
        if !attributes.is_empty() {
            let mut merged = List::from(attributes.clone());
            merged.extend(item.attributes.iter().cloned());
            item.attributes = merged;
            if let verum_ast::ItemKind::Function(ref mut func) = item.kind {
                let mut func_merged = List::new();
                for attr in attributes.iter() {
                    func_merged.push(attr.clone());
                }
                func_merged.extend(func.attributes.iter().cloned());
                func.attributes = func_merged;
            }
        }
        let span = item.span;
        Ok(Stmt::new(StmtKind::Item(item), span))
    }

    fn parse_loop_annotation_stmt(&mut self, start_pos: usize) -> ParseResult<Stmt> {
        self.stream.advance();
        let expr = self.parse_expr_no_struct()?;
        let has_semi = self.stream.consume(&TokenKind::Semicolon).is_some();
        let span = self.stream.make_span(start_pos);
        Ok(Stmt::new(StmtKind::Expr { expr, has_semi }, span))
    }

    fn parse_control_flow_loop_stmt(&mut self) -> ParseResult<Stmt> {
        let expr = self.parse_prefix_expr()?;
        let span = expr.span;
        let has_semi = self.stream.consume(&TokenKind::Semicolon).is_some();
        Ok(Stmt::new(StmtKind::Expr { expr, has_semi }, span))
    }

    fn parse_ghost_stmt(&mut self, start_pos: usize) -> ParseResult<Stmt> {
        match self.stream.peek_nth_kind(1) {
            Some(TokenKind::LBrace) => {
                self.stream.advance();
                let block = self.parse_block()?;
                let span = self.stream.make_span(start_pos);
                Ok(Stmt::new(
                    StmtKind::Expr {
                        expr: Expr::new(ExprKind::Block(block), span),
                        has_semi: false,
                    },
                    span,
                ))
            }
            Some(TokenKind::Invariant) => {
                self.stream.advance();
                self.stream.advance();
                let expr = if self.stream.check(&TokenKind::LBrace) {
                    let block = self.parse_block()?;
                    let span = self.stream.make_span(start_pos);
                    Expr::new(ExprKind::Block(block), span)
                } else {
                    self.parse_expr_no_struct()?
                };
                let has_semi = self.stream.consume(&TokenKind::Semicolon).is_some();
                let span = self.stream.make_span(start_pos);
                Ok(Stmt::new(StmtKind::Expr { expr, has_semi }, span))
            }
            _ => self.parse_expr_stmt(),
        }
    }

    /// Parse a block `{ ... }` using an explicit heap-allocated frame stack so
    /// nested blocks consume O(1) native stack while honoring `MAX_RECURSION_DEPTH`.
    pub fn parse_block(&mut self) -> ParseResult<Block> {
        if self.stream.check(&TokenKind::LBrace)
            && self.stream.peek_nth_kind(1) == Some(&TokenKind::RBrace)
        {
            self.enter_recursion()?;
            let start_span = self.stream.expect(TokenKind::LBrace)?.span;
            let end_span = self.stream.expect(TokenKind::RBrace)?.span;
            self.exit_recursion();
            let span = Span::new(start_span.start, end_span.end, start_span.file_id);
            return Ok(Block::new(List::new(), Maybe::None, span));
        }
        match self.parse_brace_construct(true)? {
            BraceOutcome::Block(block) => Ok(block),
            BraceOutcome::Expr(expr) => {
                let span = expr.span;
                Ok(Block::new(List::new(), Maybe::Some(Heap::new(expr)), span))
            }
        }
    }

    /// Parse `{ ... }` in expression position (Block, MapLiteral, MapComprehension, or SetLiteral)
    /// without speculative exponential re-parsing or per-brace native recursion.
    pub(crate) fn parse_brace_expr_iterative(&mut self) -> ParseResult<Expr> {
        if self.stream.check(&TokenKind::LBrace)
            && self.stream.peek_nth_kind(1) == Some(&TokenKind::RBrace)
        {
            let start_span = self.stream.expect(TokenKind::LBrace)?.span;
            let end_span = self.stream.expect(TokenKind::RBrace)?.span;
            let span = Span::new(start_span.start, end_span.end, start_span.file_id);
            return Ok(Expr::new(
                ExprKind::MapLiteral {
                    entries: List::new(),
                },
                span,
            ));
        }
        match self.parse_brace_construct(false)? {
            BraceOutcome::Expr(expr) => Ok(expr),
            BraceOutcome::Block(block) => {
                let span = block.span;
                Ok(Expr::new(ExprKind::Block(block), span))
            }
        }
    }

    fn parse_brace_construct(&mut self, root_is_block: bool) -> ParseResult<BraceOutcome> {
        let mut entered_depth = 0usize;
        let result = self.parse_brace_construct_inner(root_is_block, &mut entered_depth);
        while entered_depth > 0 {
            self.exit_recursion();
            entered_depth -= 1;
        }
        result
    }

    fn is_unambiguous_stmt_start(&self) -> bool {
        match self.stream.peek_kind() {
            Some(
                TokenKind::Semicolon
                | TokenKind::Let
                | TokenKind::Defer
                | TokenKind::Errdefer
                | TokenKind::Provide
                | TokenKind::Type
                | TokenKind::Const
                | TokenKind::Mount
                | TokenKind::Static
                | TokenKind::Implement
                | TokenKind::Pure
                | TokenKind::Extern,
            ) => true,
            Some(TokenKind::Fn) => !matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::LParen | TokenKind::Lt)
            ),
            Some(TokenKind::Context) => matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::Ident(_) | TokenKind::Protocol | TokenKind::Async)
            ),
            Some(TokenKind::Async) => matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::Fn | TokenKind::Context)
            ),
            Some(TokenKind::Meta) => matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::Fn | TokenKind::Async)
            ),
            Some(TokenKind::Unsafe) => self.stream.peek_nth_kind(1) == Some(&TokenKind::Fn),
            Some(TokenKind::At) => !self.looks_like_macro_call_not_attribute(),
            Some(TokenKind::Invariant | TokenKind::Decreases) => !matches!(
                self.stream.peek_nth_kind(1),
                Some(
                    TokenKind::Colon
                        | TokenKind::Comma
                        | TokenKind::RBrace
                        | TokenKind::Dot
                        | TokenKind::LParen
                )
            ),
            Some(TokenKind::Ident(name)) if name.as_str() == "ghost" => matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::LBrace | TokenKind::Invariant)
            ),
            _ => false,
        }
    }

    fn try_push_iterative_block_frame(
        &mut self,
        parents: &mut Vec<BlockFrame>,
        current: &mut BlockFrame,
        attributes: Vec<Attribute>,
        stmt_start_span: Span,
        allow_ghost: bool,
        entered_depth: &mut usize,
    ) -> ParseResult<bool> {
        let expr_start_pos = self.stream.position();
        let next_frame = if self.stream.check(&TokenKind::LBrace)
            && self.stream.peek_nth_kind(1) != Some(&TokenKind::RBrace)
        {
            self.enter_recursion()?;
            *entered_depth += 1;
            let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;
            Some(BlockFrame {
                open_brace_span,
                expr_start_span: open_brace_span,
                expr_start_pos,
                attributes,
                can_be_map_or_set: true,
                wrapper: BlockFrameWrapper::PlainBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            })
        } else if self.stream.check(&TokenKind::Unsafe)
            && self.stream.peek_nth_kind(1) == Some(&TokenKind::LBrace)
        {
            self.enter_recursion()?;
            *entered_depth += 1;
            let kw_span = self.stream.expect(TokenKind::Unsafe)?.span;
            let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;
            Some(BlockFrame {
                open_brace_span,
                expr_start_span: kw_span,
                expr_start_pos,
                attributes,
                can_be_map_or_set: false,
                wrapper: BlockFrameWrapper::UnsafeBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            })
        } else if self.stream.check(&TokenKind::Async)
            && (self.stream.peek_nth_kind(1) == Some(&TokenKind::LBrace)
                || (self.stream.peek_nth_kind(1) == Some(&TokenKind::Move)
                    && self.stream.peek_nth_kind(2) == Some(&TokenKind::LBrace)))
        {
            self.enter_recursion()?;
            *entered_depth += 1;
            let kw_span = self.stream.expect(TokenKind::Async)?.span;
            let _ = self.stream.consume(&TokenKind::Move);
            let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;
            Some(BlockFrame {
                open_brace_span,
                expr_start_span: kw_span,
                expr_start_pos,
                attributes,
                can_be_map_or_set: false,
                wrapper: BlockFrameWrapper::AsyncBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            })
        } else if self.stream.check(&TokenKind::Meta)
            && self.stream.peek_nth_kind(1) == Some(&TokenKind::LBrace)
        {
            self.enter_recursion()?;
            *entered_depth += 1;
            let kw_span = self.stream.expect(TokenKind::Meta)?.span;
            let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;
            Some(BlockFrame {
                open_brace_span,
                expr_start_span: kw_span,
                expr_start_pos,
                attributes,
                can_be_map_or_set: false,
                wrapper: BlockFrameWrapper::MetaBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            })
        } else if allow_ghost
            && matches!(self.stream.peek_kind(), Some(TokenKind::Ident(name)) if name.as_str() == "ghost")
            && self.stream.peek_nth_kind(1) == Some(&TokenKind::LBrace)
        {
            self.enter_recursion()?;
            *entered_depth += 1;
            self.stream.advance(); // consume `ghost`
            let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;
            Some(BlockFrame {
                open_brace_span,
                expr_start_span: stmt_start_span,
                expr_start_pos,
                attributes,
                can_be_map_or_set: false,
                wrapper: BlockFrameWrapper::GhostBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            })
        } else {
            None
        };

        if let Some(frame) = next_frame {
            let prev = std::mem::replace(current, frame);
            parents.push(prev);
            return Ok(true);
        }
        Ok(false)
    }

    fn recover_block_stmt_error(&mut self, e: ParseError, pos_before: usize) {
        self.error(e);
        if self.is_aborted() {
            return;
        }
        let at_clean_boundary = self.recovered_clean_boundary
            && self
                .stream
                .peek()
                .is_some_and(|t| crate::recovery::can_start_statement(&t.kind));
        if !at_clean_boundary {
            let skipped = self.synchronize();
            if skipped == 0 && self.stream.position() == pos_before {
                self.stream.advance();
            }
        }
    }

    fn parse_non_brace_stmt_into(
        &mut self,
        stmts: &mut Vec<Stmt>,
        pos_before: usize,
        mut attributes: Vec<Attribute>,
    ) -> BlockStmtStep {
        let stmt_result = if self.stream.check(&TokenKind::Semicolon) {
            self.err_empty_stmt()
        } else if attributes.is_empty()
            && self.stream.check(&TokenKind::At)
            && self.looks_like_macro_call_not_attribute()
        {
            self.parse_expr_stmt()
        } else {
            self.parse_stmt_dispatch(pos_before, &mut attributes)
        };

        match stmt_result {
            Ok(mut stmt) => {
                if !attributes.is_empty() {
                    stmt.attributes = attributes;
                }
                let is_expr_no_semi = matches!(
                    stmt.kind,
                    StmtKind::Expr {
                        has_semi: false,
                        ..
                    }
                );
                let next_is_rbrace = self.stream.check(&TokenKind::RBrace);
                let has_attributes = !stmt.attributes.is_empty();
                if is_expr_no_semi && next_is_rbrace && !has_attributes {
                    if let StmtKind::Expr { expr: e, .. } = stmt.kind {
                        return BlockStmtStep::SetTailExpr(Heap::new(e));
                    }
                }
                let is_block_form = matches!(
                    &stmt.kind,
                    StmtKind::Defer(_)
                        | StmtKind::Errdefer(_)
                        | StmtKind::LetElse { .. }
                        | StmtKind::ProvideScope { .. }
                );
                if is_block_form && self.stream.check(&TokenKind::Semicolon) {
                    self.stream.advance();
                }
                stmts.push(stmt);
                BlockStmtStep::Continue
            }
            Err(e) => {
                if self.is_aborted() {
                    return BlockStmtStep::Abort(Box::new(e));
                }
                self.recover_block_stmt_error(e, pos_before);
                BlockStmtStep::Continue
            }
        }
    }

    fn err_unclosed_block(&self, open_brace_span: Span) -> ParseResult<BraceOutcome> {
        let end_span = self.stream.current_span();
        let span = Span::new(
            open_brace_span.start,
            end_span.end.max(open_brace_span.end),
            open_brace_span.file_id,
        );
        Err(ParseError::stmt_unclosed_block(span).with_help("missing closing '}' for block"))
    }

    fn err_aborted_block(&self) -> ParseResult<BraceOutcome> {
        Err(ParseError::invalid_syntax(
            "parsing aborted due to safety limit",
            self.stream.current_span(),
        ))
    }

    fn close_brace_frame_and_deliver(
        &mut self,
        parents: &mut Vec<BlockFrame>,
        current: &mut BlockFrame,
        entered_depth: &mut usize,
    ) -> ParseResult<Option<BraceOutcome>> {
        let end_span = self.stream.expect(TokenKind::RBrace)?.span;
        let finished = std::mem::replace(
            current,
            BlockFrame {
                open_brace_span: end_span,
                expr_start_span: end_span,
                expr_start_pos: 0,
                attributes: Vec::new(),
                can_be_map_or_set: false,
                wrapper: BlockFrameWrapper::RootBlock,
                stmts: Vec::new(),
                tail_expr: Maybe::None,
            },
        );
        let block_span = Span::new(
            finished.open_brace_span.start,
            end_span.end,
            finished.open_brace_span.file_id,
        );
        let block = Block::new(List::from(finished.stmts), finished.tail_expr, block_span);
        self.exit_recursion();
        *entered_depth -= 1;

        let (expr, attrs, expr_start_pos, allow_continuation) = match finished.wrapper {
            BlockFrameWrapper::RootBlock => return Ok(Some(BraceOutcome::Block(block))),
            BlockFrameWrapper::RootExpr => {
                return Ok(Some(BraceOutcome::Expr(Expr::new(
                    ExprKind::Block(block),
                    block_span,
                ))));
            }
            BlockFrameWrapper::PlainBlock => (
                Expr::new(ExprKind::Block(block), block_span),
                finished.attributes,
                finished.expr_start_pos,
                true,
            ),
            BlockFrameWrapper::UnsafeBlock => {
                let span = Span::new(
                    finished.expr_start_span.start,
                    end_span.end,
                    finished.expr_start_span.file_id,
                );
                (
                    Expr::new(ExprKind::Unsafe(block), span),
                    finished.attributes,
                    finished.expr_start_pos,
                    true,
                )
            }
            BlockFrameWrapper::AsyncBlock => {
                let span = Span::new(
                    finished.expr_start_span.start,
                    end_span.end,
                    finished.expr_start_span.file_id,
                );
                (
                    Expr::new(ExprKind::Async(block), span),
                    finished.attributes,
                    finished.expr_start_pos,
                    true,
                )
            }
            BlockFrameWrapper::MetaBlock => {
                let span = Span::new(
                    finished.expr_start_span.start,
                    end_span.end,
                    finished.expr_start_span.file_id,
                );
                (
                    Expr::new(ExprKind::Meta(block), span),
                    finished.attributes,
                    finished.expr_start_pos,
                    true,
                )
            }
            BlockFrameWrapper::GhostBlock => {
                let span = Span::new(
                    finished.expr_start_span.start,
                    end_span.end,
                    finished.expr_start_span.file_id,
                );
                (
                    Expr::new(ExprKind::Block(block), span),
                    finished.attributes,
                    finished.expr_start_pos,
                    false,
                )
            }
        };

        self.deliver_brace_expr_to_parents(
            parents,
            current,
            entered_depth,
            expr,
            attrs,
            expr_start_pos,
            allow_continuation,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn deliver_brace_expr_to_parents(
        &mut self,
        parents: &mut Vec<BlockFrame>,
        current: &mut BlockFrame,
        entered_depth: &mut usize,
        mut expr: Expr,
        mut attrs: Vec<Attribute>,
        mut expr_start_pos: usize,
        mut allow_continuation: bool,
    ) -> ParseResult<Option<BraceOutcome>> {
        loop {
            let Some(parent) = parents.pop() else {
                return Ok(Some(BraceOutcome::Expr(expr)));
            };
            *current = parent;

            if allow_continuation {
                let pos_before = self.stream.position();
                match self.continue_expr_from_lhs(expr, expr_start_pos, 0) {
                    Ok(continued) => expr = continued,
                    Err(e) if self.is_aborted() => return Err(e),
                    Err(e) => {
                        self.recover_block_stmt_error(e, pos_before);
                        return Ok(None);
                    }
                }
            }

            if current.can_be_map_or_set
                && current.stmts.is_empty()
                && attrs.is_empty()
                && (self.stream.check(&TokenKind::Colon) || self.stream.check(&TokenKind::Comma))
            {
                let is_map = self.stream.check(&TokenKind::Colon);
                let open_span = current.open_brace_span;
                let parent_attrs = std::mem::take(&mut current.attributes);
                let parent_start_pos = current.expr_start_pos;
                let res = if is_map {
                    self.finish_map_literal_or_comprehension(open_span, expr)
                } else {
                    self.finish_set_literal(open_span, expr)
                };
                self.exit_recursion();
                *entered_depth -= 1;
                match res {
                    Ok(coll_expr) => {
                        expr = coll_expr;
                        attrs = parent_attrs;
                        expr_start_pos = parent_start_pos;
                        allow_continuation = true;
                        continue;
                    }
                    Err(e) if self.is_aborted() || parents.is_empty() => return Err(e),
                    Err(e) => {
                        if let Some(grandparent) = parents.pop() {
                            *current = grandparent;
                            self.recover_block_stmt_error(e, self.stream.position());
                            return Ok(None);
                        }
                        return Err(e);
                    }
                }
            }

            self.commit_expr_into_frame(current, expr, attrs, allow_continuation);
            return Ok(None);
        }
    }

    fn commit_expr_into_frame(
        &mut self,
        current: &mut BlockFrame,
        expr: Expr,
        attrs: Vec<Attribute>,
        allow_continuation: bool,
    ) {
        current.can_be_map_or_set = false;
        let has_semi = allow_continuation && self.stream.consume(&TokenKind::Semicolon).is_some();
        if !has_semi && self.stream.check(&TokenKind::RBrace) && attrs.is_empty() {
            current.tail_expr = Maybe::Some(Heap::new(expr));
            return;
        }
        if allow_continuation
            && !has_semi
            && !self.is_block_form_expr(&expr)
            && !self.stream.check(&TokenKind::RBrace)
            && !self.stream.at_end()
        {
            self.error(ParseError::missing_semicolon(
                self.stream.current_span(),
                "expression statement",
            ));
        }
        let span = expr.span;
        let mut stmt = Stmt::new(StmtKind::Expr { expr, has_semi }, span);
        if !attrs.is_empty() {
            stmt.attributes = attrs;
        }
        current.stmts.push(stmt);
    }

    fn parse_first_brace_expr_step(
        &mut self,
        parents: &mut Vec<BlockFrame>,
        current: &mut BlockFrame,
        entered_depth: &mut usize,
    ) -> ParseResult<Option<BraceOutcome>> {
        let pos_before = self.stream.position();
        self.recovered_clean_boundary = false;
        if let Err(e) = self.check_invalid_expr_stmt_start() {
            current.can_be_map_or_set = false;
            self.recover_block_stmt_error(e, pos_before);
            return Ok(None);
        }

        let first_res = if matches!(
            self.stream.peek_kind(),
            Some(TokenKind::For | TokenKind::While | TokenKind::Loop)
        ) {
            self.parse_prefix_expr()
        } else {
            self.parse_expr()
        };

        let expr = match first_res {
            Ok(expr) => expr,
            Err(e) if self.is_aborted() => return Err(e),
            Err(e) => {
                current.can_be_map_or_set = false;
                self.recover_block_stmt_error(e, pos_before);
                return Ok(None);
            }
        };

        if self.stream.check(&TokenKind::Colon) || self.stream.check(&TokenKind::Comma) {
            let is_map = self.stream.check(&TokenKind::Colon);
            let open_span = current.open_brace_span;
            let parent_attrs = std::mem::take(&mut current.attributes);
            let parent_start_pos = current.expr_start_pos;
            let res = if is_map {
                self.finish_map_literal_or_comprehension(open_span, expr)
            } else {
                self.finish_set_literal(open_span, expr)
            };
            self.exit_recursion();
            *entered_depth -= 1;
            return match res {
                Ok(coll_expr) => self.deliver_brace_expr_to_parents(
                    parents,
                    current,
                    entered_depth,
                    coll_expr,
                    parent_attrs,
                    parent_start_pos,
                    true,
                ),
                Err(e) if self.is_aborted() || parents.is_empty() => Err(e),
                Err(e) => {
                    if let Some(parent) = parents.pop() {
                        *current = parent;
                        self.recover_block_stmt_error(e, self.stream.position());
                        Ok(None)
                    } else {
                        Err(e)
                    }
                }
            };
        }

        self.commit_expr_into_frame(current, expr, Vec::new(), true);
        Ok(None)
    }

    fn parse_brace_construct_inner(
        &mut self,
        root_is_block: bool,
        entered_depth: &mut usize,
    ) -> ParseResult<BraceOutcome> {
        self.enter_recursion()?;
        *entered_depth += 1;
        let root_start_pos = self.stream.position();
        let open_brace_span = self.stream.expect(TokenKind::LBrace)?.span;

        let mut parents: Vec<BlockFrame> = Vec::new();
        let mut current = BlockFrame {
            open_brace_span,
            expr_start_span: open_brace_span,
            expr_start_pos: root_start_pos,
            attributes: Vec::new(),
            can_be_map_or_set: !root_is_block,
            wrapper: if root_is_block {
                BlockFrameWrapper::RootBlock
            } else {
                BlockFrameWrapper::RootExpr
            },
            stmts: Vec::new(),
            tail_expr: Maybe::None,
        };

        loop {
            if self.stream.check(&TokenKind::RBrace) {
                if let Some(done) =
                    self.close_brace_frame_and_deliver(&mut parents, &mut current, entered_depth)?
                {
                    return Ok(done);
                }
                continue;
            }

            if self.stream.at_end() {
                return self.err_unclosed_block(current.open_brace_span);
            }

            if !self.tick() || self.is_aborted() {
                return self.err_aborted_block();
            }

            if current.can_be_map_or_set && current.stmts.is_empty() {
                if self.is_unambiguous_stmt_start() {
                    current.can_be_map_or_set = false;
                } else {
                    let stmt_start_span = self.stream.current_span();
                    if self.try_push_iterative_block_frame(
                        &mut parents,
                        &mut current,
                        Vec::new(),
                        stmt_start_span,
                        false,
                        entered_depth,
                    )? {
                        continue;
                    }
                    if let Some(done) =
                        self.parse_first_brace_expr_step(&mut parents, &mut current, entered_depth)?
                    {
                        return Ok(done);
                    }
                    continue;
                }
            }

            let pos_before = self.stream.position();
            let stmt_start_span = self.stream.current_span();
            self.recovered_clean_boundary = false;

            let attributes = if self.stream.check(&TokenKind::Semicolon)
                || (self.stream.check(&TokenKind::At) && self.looks_like_macro_call_not_attribute())
            {
                Vec::new()
            } else {
                match self.parse_attributes() {
                    Ok(attrs) => attrs,
                    Err(e) if self.is_aborted() => return Err(e),
                    Err(e) => {
                        self.recover_block_stmt_error(e, pos_before);
                        continue;
                    }
                }
            };

            if self.try_push_iterative_block_frame(
                &mut parents,
                &mut current,
                attributes.clone(),
                stmt_start_span,
                true,
                entered_depth,
            )? {
                continue;
            }

            match self.parse_non_brace_stmt_into(&mut current.stmts, pos_before, attributes) {
                BlockStmtStep::Continue => {}
                BlockStmtStep::SetTailExpr(e) => {
                    current.tail_expr = Maybe::Some(e);
                }
                BlockStmtStep::Abort(e) => return Err(*e),
            }
        }
    }

    /// Parse a let statement: `let pattern = expr;` or `let pattern: Type = expr;`
    fn parse_let_stmt(&mut self) -> ParseResult<Stmt> {
        let start_token = self.stream.expect(TokenKind::Let)?;
        let start_span = start_token.span;

        // E040: Check for missing pattern (let = 5;)
        if self.stream.check(&TokenKind::Eq) {
            return Err(ParseError::let_missing_pattern(self.stream.current_span()));
        }

        // Literal patterns (like `let 0 = x;`) and range patterns (like `let 0..10 = x;`)
        // are valid in Verum - they're used for refutable pattern matching.
        // The pattern parser handles these correctly.

        // Parse pattern using hand-written parser
        let pattern = self.parse_pattern_adapter()?;

        // UPPERCASE-LET-BINDING (T0253): the shared pattern grammar parses
        // a bare capitalized `let` target as a unit-variant pattern (the
        // `first_name` uppercase arm in pattern.rs). That name-shape guess
        // is right for a *refutable* match arm but wrong for the
        // *irrefutable* target of a plain `let`, where it is really a fresh
        // variable binding (`let A_scaled = mul(...)`, `let Lambda = ...` —
        // the pervasive core/math idiom). Reinterpret it as the `Ident`
        // binding the programmer meant so BOTH type checking and codegen
        // (which handle `Ident` bindings, not bare unit-variant patterns)
        // see the binding rather than failing with "not a defined constant"
        // / "undefined variable".
        let pattern = Self::rebind_bare_unit_variant_let_target(pattern);

        // E088: Check for guard in let (guards only in match)
        if self.stream.check(&TokenKind::If) {
            return Err(ParseError::pattern_invalid_let(
                "guards are not allowed in let patterns (only in match)",
                self.stream.current_span(),
            ));
        }

        // E088: Check for or-pattern in let without =
        if self.stream.check(&TokenKind::Pipe) {
            return Err(ParseError::pattern_invalid_let(
                "or-patterns are not allowed in let statements",
                self.stream.current_span(),
            ));
        }

        // Optional type annotation
        let ty = if self.stream.consume(&TokenKind::Colon).is_some() {
            // E043: Check for missing type after colon (let x: = 5;)
            if self.stream.check(&TokenKind::Eq) {
                return Err(ParseError::let_invalid_type_or_pattern(
                    "missing type after ':'",
                    self.stream.current_span(),
                ));
            }
            // E043: Check for invalid type (let x: 123 = 5;)
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Integer(_)) | Some(TokenKind::Float(_))
            ) {
                return Err(ParseError::let_invalid_type_or_pattern(
                    "literals cannot be used as types",
                    self.stream.current_span(),
                ));
            }
            let ty = self.parse_type_adapter()?;
            Maybe::Some(ty)
        } else {
            Maybe::None
        };

        // E088: Check for invalid assignment operators
        if self.stream.check(&TokenKind::EqEq) {
            return Err(ParseError::pattern_invalid_let(
                "use '=' not '==' for assignment in let",
                self.stream.current_span(),
            ));
        }
        if self.stream.check(&TokenKind::FatArrow) {
            return Err(ParseError::pattern_invalid_let(
                "use '=' not '=>' for assignment in let",
                self.stream.current_span(),
            ));
        }

        // E042: Check for missing equals when there's something that looks like a value
        // This catches cases like `let x 5;` (missing =)
        if !self.stream.check(&TokenKind::Eq)
            && !self.stream.check(&TokenKind::Semicolon)
            && !self.stream.check(&TokenKind::RBrace)
            && !self.stream.at_end()
            && ty.is_none()
        {
            // Check for literals or identifiers that look like values
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Integer(_))
                    | Some(TokenKind::Float(_))
                    | Some(TokenKind::InterpolatedString(_))
                    | Some(TokenKind::Char(_))
                    | Some(TokenKind::True)
                    | Some(TokenKind::False)
            ) {
                return Err(ParseError::let_missing_equals(self.stream.current_span()));
            }
            // Also catch operators after pattern (expressions cannot be patterns)
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Plus)
                    | Some(TokenKind::Minus)
                    | Some(TokenKind::Star)
                    | Some(TokenKind::Slash)
            ) {
                return Err(ParseError::pattern_invalid_let(
                    "expressions cannot be used as patterns",
                    self.stream.current_span(),
                ));
            }
        }

        // Optional initializer
        let value = if self.stream.consume(&TokenKind::Eq).is_some() {
            // E041: Check for missing value after equals (let x =;)
            if self.stream.check(&TokenKind::Semicolon) {
                return Err(ParseError::let_missing_value(self.stream.current_span()));
            }
            let expr = self.parse_expr_adapter()?;
            Maybe::Some(expr)
        } else {
            Maybe::None
        };

        // Semicolon is required unless at block end or EOF
        let end_span = if self.stream.check(&TokenKind::RBrace) || self.stream.at_end() {
            // At block end or EOF - semicolon optional
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                // Use the span of the last parsed element
                value
                    .as_ref()
                    .map(|v| v.span)
                    .unwrap_or_else(|| ty.as_ref().map(|t| t.span).unwrap_or(pattern.span))
            }
        } else if self.stream.check(&TokenKind::Semicolon) {
            // Semicolon present
            // SAFETY: check() above confirmed Semicolon exists
            self.stream
                .advance()
                .expect("Semicolon check above guarantees token exists")
                .span
        } else {
            // E010: Missing semicolon - another statement/expression follows
            return Err(ParseError::missing_semicolon(
                self.stream.current_span(),
                "let statement",
            ));
        };

        let span = Span::new(start_span.start, end_span.end, start_span.file_id);

        Ok(Stmt::new(StmtKind::Let { pattern, ty, value }, span))
    }

    /// Reinterpret a bare unit-variant `let` target as the `Ident`
    /// binding it truly is (UPPERCASE-LET-BINDING, T0253).
    ///
    /// The shared pattern grammar applies a name-shape heuristic: a bare
    /// capitalized identifier with no payload parses as a unit-variant
    /// pattern (`PatternKind::Variant { data: None }`). That is correct
    /// for a *refutable* match arm — it tells `Add` (variant) from `add`
    /// (binding) apart — but wrong for the *irrefutable* target of a
    /// plain `let`: a bare unit-variant binds nothing, so it is never a
    /// useful destructure. The payload / record destructures
    /// (`let Some(x)`, `let Point { .. }`) carry `data: Some(..)` and are
    /// left untouched, and `mut` / `ref` targets already parse straight
    /// to `Ident` (pattern.rs: the "ref or mut ⇒ binding pattern" arm),
    /// so none of them reach here. What the programmer wrote is a fresh
    /// variable (`let A_scaled = mul(...)`, `let Lambda = ...` — the
    /// pervasive core/math idiom) which otherwise fails downstream as
    /// "Pattern 'A_scaled' is not a defined constant" (type check) and
    /// "undefined variable" (codegen). Refutable matching keeps its own
    /// syntax (`if let`, `let … else`, `match`), none of which route
    /// through `parse_let_stmt`; qualified targets (`Ns.Variant`) are
    /// multi-segment, so `as_ident()` returns `None` and they are
    /// preserved.
    fn rebind_bare_unit_variant_let_target(pattern: Pattern) -> Pattern {
        use verum_ast::PatternKind;
        // `path.as_ident()` yields `Some` only for a single unqualified
        // `Name` segment, so qualified `Ns.Variant` targets (multi-segment)
        // are preserved. `data: Maybe::None` restricts this to bare unit
        // variants; payload / record forms keep their destructure.
        let rebound_name: Option<verum_ast::Ident> = match &pattern.kind {
            PatternKind::Variant {
                path,
                data: Maybe::None,
            } => path.as_ident().cloned(),
            _ => None,
        };
        if let Some(name) = rebound_name {
            let span = pattern.span;
            return Pattern::new(
                PatternKind::Ident {
                    by_ref: false,
                    mutable: false,
                    name,
                    subpattern: Maybe::None,
                },
                span,
            );
        }
        pattern
    }

    /// Parse a let-else statement: `let pattern = expr else { block };`
    fn parse_let_else_stmt(&mut self) -> ParseResult<Stmt> {
        let start_token = self.stream.expect(TokenKind::Let)?;
        let start_span = start_token.span;

        // Parse pattern
        let pattern = self.parse_pattern_adapter()?;

        // Optional type annotation
        let ty = if self.stream.consume(&TokenKind::Colon).is_some() {
            let ty = self.parse_type_adapter()?;
            Maybe::Some(ty)
        } else {
            Maybe::None
        };

        // Required initializer
        self.stream.expect(TokenKind::Eq)?;
        let value = self.parse_expr_adapter()?;

        // Else keyword and block
        self.stream.expect(TokenKind::Else)?;

        // E040: Check for missing else block (let Some(x) = value else;)
        if self.stream.check(&TokenKind::Semicolon) || self.stream.at_end() {
            return Err(ParseError::let_missing_pattern(self.stream.current_span())
                .with_help("let-else requires a block after 'else'"));
        }

        let else_block = self.parse_block()?;

        // Optional semicolon
        let end_span = if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
            semi.span
        } else {
            else_block.span
        };

        let span = Span::new(start_span.start, end_span.end, start_span.file_id);

        Ok(Stmt::new(
            StmtKind::LetElse {
                pattern,
                ty,
                value,
                else_block,
            },
            span,
        ))
    }

    /// Parse a defer statement: `defer expr;` or `defer { block }`
    fn parse_defer_stmt(&mut self) -> ParseResult<Stmt> {
        // Consume "defer" keyword
        let start_token = self.stream.expect(TokenKind::Defer)?;
        let start_span = start_token.span;

        // E045: Check for missing defer body (defer;)
        if self.stream.check(&TokenKind::Semicolon) {
            return Err(ParseError::defer_invalid(
                "defer statement requires an expression or block",
                self.stream.current_span(),
            ));
        }

        // E045: Check for invalid defer expression (defer let x = 5;)
        if self.stream.check(&TokenKind::Let) {
            return Err(ParseError::defer_invalid(
                "defer requires an expression, not a let statement",
                self.stream.current_span(),
            ));
        }

        // Parse the deferred expression (could be a block or a simple expr)
        let expr = self.parse_expr_adapter()?;
        let expr_span = expr.span;

        // Block expressions don't require semicolon, others do
        let is_block = matches!(expr.kind, verum_ast::ExprKind::Block(_));

        let end_span = if is_block {
            // Optional semicolon for block expressions
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                expr_span
            }
        } else if self.allows_semicolon_omission() {
            // Optional semicolon for non-block expressions
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                expr_span
            }
        } else {
            // Required semicolon
            let semi = self.stream.expect(TokenKind::Semicolon)?;
            semi.span
        };

        let span = Span::new(start_span.start, end_span.end, start_span.file_id);

        Ok(Stmt::new(StmtKind::Defer(expr), span))
    }

    /// Parse an errdefer statement: `errdefer expr;` or `errdefer { block }`
    ///
    /// Errdefer is similar to defer but only executes when the scope exits
    /// via an error path (e.g., when a function returns an error or panics).
    ///
    /// Grammar from verum.ebnf v2.8:
    /// ```text
    /// defer_stmt = 'defer' , defer_body | 'errdefer' , defer_body ;
    /// defer_body = expression , ';' | block_expr ;
    /// ```
    ///
    /// Examples:
    /// - `errdefer file.close();` - expression form
    /// - `errdefer { cleanup(); log_error(); }` - block form
    fn parse_errdefer_stmt(&mut self) -> ParseResult<Stmt> {
        // Consume "errdefer" keyword
        let start_token = self.stream.expect(TokenKind::Errdefer)?;
        let start_span = start_token.span;

        // E045: Check for missing errdefer body (errdefer;)
        if self.stream.check(&TokenKind::Semicolon) {
            return Err(ParseError::defer_invalid(
                "errdefer statement requires an expression or block",
                self.stream.current_span(),
            ));
        }

        // E045: Check for invalid errdefer expression (errdefer let x = 5;)
        if self.stream.check(&TokenKind::Let) {
            return Err(ParseError::defer_invalid(
                "errdefer requires an expression, not a let statement",
                self.stream.current_span(),
            ));
        }

        // Parse the deferred expression (could be a block or a simple expr)
        let expr = self.parse_expr_adapter()?;
        let expr_span = expr.span;

        // Block expressions don't require semicolon, others do
        let is_block = matches!(expr.kind, verum_ast::ExprKind::Block(_));

        let end_span = if is_block {
            // Optional semicolon for block expressions
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                expr_span
            }
        } else if self.allows_semicolon_omission() {
            // Optional semicolon for non-block expressions
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                expr_span
            }
        } else {
            // Required semicolon
            let semi = self.stream.expect(TokenKind::Semicolon)?;
            semi.span
        };

        let span = Span::new(start_span.start, end_span.end, start_span.file_id);

        Ok(Stmt::new(StmtKind::Errdefer(expr), span))
    }

    /// Parse a provide statement: `provide ContextName = expr;`
    /// or block-scoped provide: `provide ContextName = expr in { block }`
    ///
    /// Supports both simple context names and path-based contexts:
    /// - Simple: `provide Logger = logger_impl;`
    /// - Path-based: `provide FileSystem.Write = write_impl;`
    /// - With alias: `provide Database as source = source_db;`
    /// - Block-scoped: `provide Database = db in { query_users() }`
    /// - Block-scoped with alias: `provide Database as backup = db in { query_users() }`
    ///
    /// Grammar (context provide with aliases and sub-context paths):
    /// ```text
    /// provide_stmt = 'provide' , context_path , [ 'as' , identifier ] , '=' , expression , ( ';' | 'in' , block_expr ) ;
    /// context_path = identifier , { '.' , identifier } ;
    /// ```
    /// Parses ONE `provide` binding's value expression.
    ///
    /// Binding power 7 stops before the `in` operator (which is (6, 7)), so
    /// the caller can still see `in { ... }` as the scope form.
    ///
    /// The identifier peek is what lets a named record literal through:
    ///
    /// ```text
    /// provide Logger = ConsoleLogger { level: 1 } { ... }
    ///                 ^^^^^^^^^^^^^^^^^^^^^^^^^^^ value  ^^^^^ scope
    /// ```
    ///
    /// Without it the `{` after the name reads as the scope block and the
    /// record's fields land in statement position. That is exactly what
    /// happened to the SECOND and later bindings of a multi-provide, which
    /// called `parse_expr_bp_no_struct` directly while the first binding
    /// used this rule: `provide A = X { .. }, B = Y { f: 1 } { body }` lost
    /// `Y`'s fields, and with an EMPTY record the misparse was silent —
    /// `B = T { }` took `{ }` as the scope, the real body became a separate
    /// statement after the provide, and both contexts were popped before it
    /// ran. The program compiled and panicked with "Context T not provided".
    ///
    /// One rule, one carrier: every binding in a provide is parsed here.
    ///
    /// `Name { … }` after `=` is GENUINELY ambiguous — it is a record
    /// literal in `provide Logger = ConsoleLogger { level: 1 } { … }`
    /// and the scope block in `provide Logger = logger { … }`. The
    /// identifier peek alone gets the first right and the second wrong,
    /// which is how the first version of this fix broke
    /// `provide A = x, B = y { body }` while repairing
    /// `provide A = X { .. }, B = Y { .. } { body }`.
    ///
    /// So: try the record-literal reading, and if what follows is not
    /// something a provide can continue with — a `,` for the next
    /// binding, a `;`, an `in`, or the `{` of the scope — the braces
    /// belonged to the scope after all. Rewind and reread without them.
    fn parse_provide_value(&mut self) -> ParseResult<verum_ast::Expr> {
        let identifier_led = matches!(
            self.stream.peek_kind(),
            Some(TokenKind::Ident(_))
                | Some(TokenKind::Some | TokenKind::None | TokenKind::Ok | TokenKind::Err)
        );
        if !identifier_led {
            // Nothing that could start a record literal: `{` is the scope.
            return self.parse_expr_bp_no_struct(7);
        }

        let checkpoint = self.stream.position();
        // The record reading can also FAIL outright — `db { seed(); }`
        // has no `field: value` pair — so the error is a rewind signal
        // exactly like a non-continuing token, not something to
        // propagate. Propagating it was the first attempt, and it made
        // every bare-identifier value a parse error.
        match self.parse_expr_bp(7) {
            Ok(value)
                if matches!(
                    self.stream.peek_kind(),
                    Some(TokenKind::Comma) | Some(TokenKind::Semicolon) | Some(TokenKind::In)
                ) || self.stream.check(&TokenKind::LBrace) =>
            {
                Ok(value)
            }
            _ => {
                self.stream.reset_to(checkpoint);
                self.parse_expr_bp_no_struct(7)
            }
        }
    }

    fn parse_provide_header(
        &mut self,
    ) -> ParseResult<(Span, Text, Maybe<Text>, Option<Heap<Expr>>, Span)> {
        let start_span = self.stream.expect(TokenKind::Provide)?.span;

        if self.stream.check(&TokenKind::Semicolon) {
            return Err(ParseError::provide_invalid(
                "provide statement requires a context name",
                self.stream.current_span(),
            ));
        }
        if matches!(
            self.stream.peek_kind(),
            Some(TokenKind::Integer(_)) | Some(TokenKind::Float(_))
        ) {
            return Err(ParseError::provide_invalid(
                "provide requires an identifier as context name, not a literal",
                self.stream.current_span(),
            ));
        }

        let mut context = self.consume_ident()?;
        while self.stream.consume(&TokenKind::Dot).is_some() {
            let segment = self.consume_ident()?;
            context = Text::from(format!("{}.{}", context.as_str(), segment.as_str()));
        }
        if self.stream.check(&TokenKind::Lt) {
            let generic_text = self.parse_provide_generic_args();
            context = Text::from(format!("{}{}", context.as_str(), generic_text));
        }

        // Layer expansion: `provide LayerName;`
        if self.stream.check(&TokenKind::Semicolon) {
            let semi_span = self.stream.current_span();
            self.stream.advance();
            return Ok((start_span, context, Maybe::None, None, semi_span));
        }

        if self.stream.check(&TokenKind::RBrace) || self.stream.at_end() {
            return Err(ParseError::provide_invalid(
                "provide statement requires '=' and a value expression",
                self.stream.current_span(),
            ));
        }
        if self.stream.check(&TokenKind::Colon) {
            self.stream.advance();
            let _ty = self.parse_type()?;
        }
        if !self.stream.check(&TokenKind::Eq)
            && !self.stream.check(&TokenKind::As)
            && !self.stream.check(&TokenKind::Dot)
        {
            if let Some(TokenKind::Ident(_)) = self.stream.peek_kind() {
                return Err(ParseError::provide_invalid(
                    "missing '=' in provide statement",
                    self.stream.current_span(),
                ));
            }
        }
        let alias = if self.stream.check(&TokenKind::As) {
            self.stream.advance();
            Maybe::Some(self.consume_ident()?)
        } else {
            Maybe::None
        };
        if alias.is_some()
            && !self.stream.check(&TokenKind::Eq)
            && (self.stream.check(&TokenKind::Semicolon) || self.stream.at_end())
        {
            return Err(ParseError::provide_invalid(
                "missing '=' after alias in provide statement",
                self.stream.current_span(),
            ));
        }
        if !self.stream.check(&TokenKind::Eq) {
            return Err(ParseError::provide_invalid(
                "expected '=' in provide statement",
                self.stream.current_span(),
            ));
        }
        self.stream.advance();
        let value = self.parse_provide_value()?;
        let value_span = value.span;
        Ok((start_span, context, alias, Some(Heap::new(value)), value_span))
    }

    fn finish_provide_layer(&self, start_span: Span, context: Text, semi_span: Span) -> Stmt {
        let span = Span::new(start_span.start, semi_span.end, start_span.file_id);
        let unit_value = Expr::new(verum_ast::ExprKind::Tuple(verum_common::List::new()), span);
        Stmt::new(
            StmtKind::Provide {
                context,
                alias: Maybe::None,
                value: Heap::new(unit_value).into(),
            },
            span,
        )
    }

    fn finish_provide_no_scope(
        &mut self,
        start_span: Span,
        context: Text,
        alias: Maybe<Text>,
        value: Heap<Expr>,
    ) -> ParseResult<Stmt> {
        let value_span = value.span;
        let end_span = if self.allows_semicolon_omission() {
            if let Some(semi) = self.stream.consume(&TokenKind::Semicolon) {
                semi.span
            } else {
                value_span
            }
        } else {
            self.stream.expect(TokenKind::Semicolon)?.span
        };
        let span = Span::new(start_span.start, end_span.end, start_span.file_id);
        Ok(Stmt::new(
            StmtKind::Provide {
                context,
                alias,
                value: value.into(),
            },
            span,
        ))
    }

    fn parse_provide_stmt(&mut self) -> ParseResult<Stmt> {
        let (start_span, context, alias, maybe_value, end_span) = self.parse_provide_header()?;
        let Some(value) = maybe_value else {
            return Ok(self.finish_provide_layer(start_span, context, end_span));
        };

        if self.stream.check(&TokenKind::Comma) {
            return self.parse_multi_provide_stmt(start_span, context, alias, *value);
        }

        let has_scope_block = if self.stream.check(&TokenKind::In) {
            self.stream.advance();
            if self.stream.check(&TokenKind::Semicolon) || self.stream.at_end() {
                return Err(ParseError::provide_invalid(
                    "missing block after 'in' in provide statement",
                    self.stream.current_span(),
                ));
            }
            true
        } else {
            self.stream.check(&TokenKind::LBrace)
        };

        if has_scope_block {
            let block = self.parse_block()?;
            let block_span = block.span;
            let block_expr = Expr::new(verum_ast::ExprKind::Block(block), block_span);
            let span = Span::new(start_span.start, block_span.end, start_span.file_id);
            return Ok(Stmt::new(
                StmtKind::ProvideScope {
                    context,
                    alias,
                    value: value.into(),
                    block: Heap::new(block_expr),
                },
                span,
            ));
        }

        self.finish_provide_no_scope(start_span, context, alias, value)
    }

    fn parse_provide_generic_args(&mut self) -> String {
        let mut depth = 0i32;
        let mut generic_text = String::from("<");
        self.stream.advance(); // consume '<'
        depth += 1;
        while depth > 0 && !self.stream.at_end() {
            match self.stream.peek_kind() {
                Some(TokenKind::Lt) => {
                    generic_text.push('<');
                    depth += 1;
                    self.stream.advance();
                }
                Some(TokenKind::Gt) | Some(TokenKind::GtGt) => {
                    if matches!(self.stream.peek_kind(), Some(TokenKind::GtGt)) {
                        generic_text.push_str(">>");
                        depth -= 2;
                    } else {
                        generic_text.push('>');
                        depth -= 1;
                    }
                    self.stream.advance();
                }
                Some(TokenKind::Comma) => {
                    generic_text.push_str(", ");
                    self.stream.advance();
                }
                Some(TokenKind::Ident(name)) => {
                    generic_text.push_str(name.as_str());
                    self.stream.advance();
                }
                _ => {
                    self.stream.advance();
                }
            }
        }
        generic_text
    }

    fn parse_multi_provide_stmt(
        &mut self,
        start_span: Span,
        context: Text,
        alias: Maybe<Text>,
        value: Expr,
    ) -> ParseResult<Stmt> {
        let mut bindings = vec![(context, alias, value)];
        while self.stream.consume(&TokenKind::Comma).is_some() {
            let next_context = self.consume_ident()?;
            let mut next_ctx_name = next_context.to_string();
            while self.stream.consume(&TokenKind::Dot).is_some() {
                let seg = self.consume_ident()?;
                next_ctx_name.push('.');
                next_ctx_name.push_str(seg.as_str());
            }
            let next_ctx = Text::from(next_ctx_name);

            if self.stream.check(&TokenKind::Colon) {
                self.stream.advance();
                let _ty = self.parse_type()?;
            }

            let next_alias = if self.stream.check(&TokenKind::As) {
                self.stream.advance();
                Maybe::Some(self.consume_ident()?)
            } else {
                Maybe::None
            };

            self.stream.expect(TokenKind::Eq)?;
            let next_value = self.parse_provide_value()?;
            bindings.push((next_ctx, next_alias, next_value));
        }

        let block = self.parse_block()?;
        let block_span = block.span;
        let block_expr = Expr::new(verum_ast::ExprKind::Block(block), block_span);

        let mut inner = block_expr;
        for (ctx, als, val) in bindings.into_iter().rev() {
            let inner_span = inner.span;
            let wrap_span = Span::new(start_span.start, inner_span.end, start_span.file_id);
            inner = Expr::new(
                verum_ast::ExprKind::Block(verum_ast::Block::new(
                    verum_common::List::from(vec![Stmt::new(
                        StmtKind::ProvideScope {
                            context: ctx,
                            alias: als,
                            value: Heap::new(val).into(),
                            block: Heap::new(inner),
                        },
                        wrap_span,
                    )]),
                    Maybe::None,
                    wrap_span,
                )),
                wrap_span,
            );
        }

        let span = Span::new(start_span.start, inner.span.end, start_span.file_id);
        Ok(Stmt::new(
            StmtKind::Expr {
                expr: inner,
                has_semi: false,
            },
            span,
        ))
    }

    fn check_invalid_expr_stmt_start(&self) -> ParseResult<()> {
        if let Some(token) = self.stream.peek() {
            let (is_invalid, msg) = match &token.kind {
                TokenKind::Plus => (true, "standalone '+' operator is not a valid expression"),
                TokenKind::Slash => (true, "standalone '/' operator is not a valid expression"),
                TokenKind::Caret => (true, "standalone '^' operator is not a valid expression"),
                TokenKind::Eq => (
                    true,
                    "standalone '=' is not a valid expression; use 'let' for bindings",
                ),
                TokenKind::PlusEq | TokenKind::MinusEq | TokenKind::StarEq | TokenKind::SlashEq => {
                    (true, "assignment operator is not a valid expression start")
                }
                TokenKind::EqEq | TokenKind::BangEq => (
                    true,
                    "standalone comparison operator is not a valid expression",
                ),
                TokenKind::Lt | TokenKind::Gt | TokenKind::LtEq | TokenKind::GtEq => (
                    true,
                    "standalone comparison operator is not a valid expression",
                ),
                TokenKind::AmpersandAmpersand => (
                    true,
                    "standalone logical operator is not a valid expression",
                ),
                TokenKind::Comma => (true, "unexpected comma; not a valid expression start"),
                TokenKind::Dot => (
                    true,
                    "unexpected '.'; field access requires a preceding expression",
                ),
                TokenKind::Colon => (true, "unexpected ':'; type annotations require a binding"),
                TokenKind::ColonColon => (
                    true,
                    "unexpected '::'; path requires a preceding identifier",
                ),
                TokenKind::FatArrow => (true, "unexpected '=>'; match arms require 'match'"),
                TokenKind::RArrow => (
                    true,
                    "unexpected '->'; return types require function signature",
                ),
                _ => (false, ""),
            };
            if is_invalid {
                return Err(ParseError::expr_stmt_invalid(msg, token.span));
            }
        }
        Ok(())
    }

    /// Parse an expression statement: `expr;` or `expr` (tail position)
    fn parse_expr_stmt(&mut self) -> ParseResult<Stmt> {
        self.check_invalid_expr_stmt_start()?;

        let expr = self.parse_expr_adapter()?;
        let span = expr.span;

        // Determine if this is a block-form expression that doesn't require semicolon
        // Block-form expressions end with `}` and naturally terminate
        let is_block_form = self.is_block_form_expr(&expr);

        // Check for semicolon
        let has_semi = self.stream.consume(&TokenKind::Semicolon).is_some();

        // E010: Non-block-form expressions require semicolons unless at tail position
        // Tail position = followed by `}` (end of block) or EOF
        // Error recovery: report error but continue parsing
        if !has_semi && !is_block_form {
            let at_tail_position = self.stream.check(&TokenKind::RBrace) || self.stream.at_end();
            if !at_tail_position {
                // Emit error but continue (error recovery)
                self.error(ParseError::missing_semicolon(
                    self.stream.current_span(),
                    "expression statement",
                ));
            }
        }

        Ok(Stmt::new(StmtKind::Expr { expr, has_semi }, span))
    }

    // ========================================================================
    // Helper Methods
    // ========================================================================

    /// Check if an expression is a "block-form" expression that ends with `}`.
    ///
    /// Block-form expressions naturally terminate and don't require semicolons
    /// even in non-tail position. This includes:
    /// - Block expressions: `{ ... }`
    /// - If expressions: `if cond { ... } else { ... }`
    /// - Match expressions: `match x { ... }`
    /// - Loop expressions: `loop { ... }`, `while cond { ... }`, `for x in iter { ... }`
    /// - Unsafe blocks: `unsafe { ... }`
    /// - Async blocks: `async { ... }`
    /// - Nursery expressions: `nursery { ... }`
    /// - Select expressions: `select { ... }`
    fn is_block_form_expr(&self, expr: &Expr) -> bool {
        use verum_ast::ExprKind;

        match &expr.kind {
            // Basic block expression
            ExprKind::Block(_) => true,
            // Control flow expressions ending with `}`
            ExprKind::If { .. } => true,
            ExprKind::Match { .. } => true,
            ExprKind::Loop { .. } => true,
            ExprKind::While { .. } => true,
            ExprKind::For { .. } => true,
            // Safety/concurrency block expressions
            ExprKind::Unsafe(_) => true,
            ExprKind::Async(_) => true,
            ExprKind::Nursery { .. } => true,
            ExprKind::Select { .. } => true,
            // Try-related expressions (all end with `}`)
            ExprKind::Try(inner) => self.is_block_form_expr(inner),
            ExprKind::TryBlock(_) => true,
            ExprKind::TryRecover { .. } => true,
            ExprKind::TryFinally { .. } => true,
            ExprKind::TryRecoverFinally { .. } => true,
            // Contract literals (contract#"...") are annotation expressions
            // that don't require semicolons when followed by the function body
            ExprKind::Literal(lit) if lit.is_contract() => true,
            _ => false,
        }
    }

    /// Check if the current token is a contextual keyword with the given name.
    fn is_contextual_keyword(&self, name: &str) -> bool {
        if let Some(TokenKind::Ident(ident)) = self.stream.peek_kind() {
            ident.as_str() == name
        } else {
            false
        }
    }

    /// Look ahead to determine if this is a let-else statement.
    ///
    /// We need to distinguish:
    /// Check if the current `@name(...)` construct looks like a macro call expression
    /// rather than an attribute attached to a declaration.
    ///
    /// Rules:
    /// - If followed by `;` → macro call expression statement
    /// - If followed by declaration keyword (type, fn, let, etc.) → attribute
    /// - If the name is a known meta-function → expression (handled by expr parser)
    fn looks_like_macro_call_not_attribute(&self) -> bool {
        // We're at @ token
        let mut stream = self.stream.clone();
        stream.advance(); // consume @

        // Get the identifier/keyword after @
        let name = match stream.peek_kind() {
            Some(TokenKind::Ident(s)) => s.clone(),
            Some(TokenKind::Const) => Text::from("const"),
            Some(TokenKind::Module) => Text::from("module"),
            Some(TokenKind::Fn) => Text::from("function"),
            _ => return false, // Not a valid @ construct
        };
        stream.advance(); // consume name

        // Check if this is a known meta-function - those are handled by expr parser
        // Note: @cfg is NOT in this list because it's primarily used as an attribute
        // for conditional compilation. When @cfg(predicate) { ... } appears at statement
        // position, it should be parsed as an attribute on the block, not as a meta-expression.
        // @cfg can still be used as a boolean expression in contexts like `if @cfg(...) { ... }`
        // because in that case, @cfg is at expression position (handled by expr parser).
        let is_known_meta = matches!(
            name.as_str(),
            "file"
                | "line"
                | "column"
                | "module"
                | "function"
                | "const"
                | "error"
                | "warning"
                | "stringify"
                | "concat"
        );
        if is_known_meta {
            return true; // Let expression parser handle it
        }

        // Skip over arguments if present: @name(...)
        if stream.check(&TokenKind::LParen) {
            stream.advance();
            let mut depth = 1;
            while depth > 0 {
                match stream.peek_kind() {
                    None => return false,
                    Some(TokenKind::LParen) => {
                        depth += 1;
                        stream.advance();
                    }
                    Some(TokenKind::RParen) => {
                        depth -= 1;
                        stream.advance();
                    }
                    _ => {
                        stream.advance();
                    }
                }
            }
        }

        // Now check what follows: if it's a statement terminator, it's a macro call
        match stream.peek_kind() {
            Some(TokenKind::Semicolon) => true, // @name(...); → macro call
            Some(TokenKind::RBrace) => true,    // @name(...) } → tail expr
            None => true,                       // End of input
            // If followed by declaration keyword or block, it's an attribute
            Some(TokenKind::Type)
            | Some(TokenKind::Fn)
            | Some(TokenKind::Let)
            | Some(TokenKind::Const)
            | Some(TokenKind::Static)
            | Some(TokenKind::Implement)
            | Some(TokenKind::Mount)
            | Some(TokenKind::For)
            | Some(TokenKind::While)
            | Some(TokenKind::If)
            | Some(TokenKind::Match)
            // LBrace indicates attribute on a block expression (e.g., @cfg(target_os = "linux") { ... })
            | Some(TokenKind::LBrace) => false, // Attribute before statement
            // Another @ - could be stacked attributes
            Some(TokenKind::At) => false,
            // Identifier after @cfg(...) - treat as attribute on the following expression statement
            // e.g., @cfg(debug_assertions) println("debug");
            Some(TokenKind::Ident(_)) => false,
            // pub, async, unsafe, pure etc. before declarations
            Some(TokenKind::Public) | Some(TokenKind::Internal) | Some(TokenKind::Protected)
            | Some(TokenKind::Async) | Some(TokenKind::Unsafe) | Some(TokenKind::Pure)
            | Some(TokenKind::Meta) | Some(TokenKind::Module)
            | Some(TokenKind::Return) | Some(TokenKind::Break) | Some(TokenKind::Continue)
            | Some(TokenKind::Loop) => false,
            // Otherwise, treat as macro call (expression continues)
            _ => true,
        }
    }

    /// Check if the current `@name(...)` looks like a meta-expression statement
    /// rather than an attribute. Used by `parse_attributes()` to stop parsing
    /// attributes when it encounters something like `@asm("lfence");`.
    ///
    /// An `@name(...)` is a meta-expression (not attribute) when:
    /// - Followed by `;` (expression statement)
    /// - Followed by `}` (trailing expression)
    /// - At end of input
    ///
    /// This prevents `@cfg(...) @asm(...);` from parsing @asm as an attribute.
    pub(crate) fn looks_like_meta_expression_not_attribute(&self) -> bool {
        // We're at @ token
        let mut stream = self.stream.clone();
        stream.advance(); // consume @

        // Get the identifier/keyword after @
        match stream.peek_kind() {
            Some(TokenKind::Ident(_))
            | Some(TokenKind::Const)
            | Some(TokenKind::Module)
            | Some(TokenKind::Fn) => {
                stream.advance();
            }
            _ => return false, // Not a valid @ construct
        }

        // Skip over arguments if present: @name(...)
        if stream.check(&TokenKind::LParen) {
            stream.advance();
            let mut depth = 1;
            while depth > 0 {
                match stream.peek_kind() {
                    None => return false,
                    Some(TokenKind::LParen) => {
                        depth += 1;
                        stream.advance();
                    }
                    Some(TokenKind::RParen) => {
                        depth -= 1;
                        stream.advance();
                    }
                    _ => {
                        stream.advance();
                    }
                }
            }
        }

        // Check what follows: if it's an expression terminator, it's NOT an attribute
        matches!(
            stream.peek_kind(),
            Some(TokenKind::Semicolon) | Some(TokenKind::RBrace) | None
        )
    }

    /// - `let x = expr else { ... }` (let-else)
    /// - `let x = expr;` (regular let)
    ///
    /// This requires scanning ahead to find the `else` keyword after the initializer.
    fn looks_like_let_else(&self) -> bool {
        let saved_pos = self.stream.position();
        let mut stream = self.stream.clone();

        // Skip past 'let'
        stream.advance();

        // Scan past the pattern by tracking delimiter depth until we find '=' at depth 0.
        // This approach (delimiter scanning) is more robust than trying to fully parse
        // the pattern, which would be complex and error-prone for lookahead purposes.
        let mut depth = 0;
        loop {
            match stream.peek_kind() {
                None | Some(TokenKind::Semicolon) => {
                    return false;
                }
                Some(TokenKind::LParen) | Some(TokenKind::LBracket) | Some(TokenKind::LBrace) => {
                    depth += 1;
                    stream.advance();
                }
                Some(TokenKind::RParen) | Some(TokenKind::RBracket) | Some(TokenKind::RBrace) => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                    stream.advance();
                }
                Some(TokenKind::Eq) => {
                    if depth == 0 {
                        break;
                    }
                    stream.advance();
                }
                Some(TokenKind::Colon) => {
                    if depth == 0 {
                        // Type annotation, keep scanning
                        stream.advance();
                        continue;
                    }
                    stream.advance();
                }
                _ => {
                    stream.advance();
                }
            }
        }

        // Now scan for 'else' keyword after expression
        stream.advance(); // Skip '='

        // Skip the expression (scan for 'else' at depth 0)
        // We need to stop at statement-starting keywords when depth == 0
        // because those indicate a new statement, not continuation of let-else
        depth = 0;
        loop {
            match stream.peek_kind() {
                None | Some(TokenKind::Semicolon) => {
                    return false;
                }
                // Stop at statement-starting keywords at depth 0
                // These indicate a new statement, not let-else continuation
                Some(TokenKind::If)
                | Some(TokenKind::While)
                | Some(TokenKind::For)
                | Some(TokenKind::Match)
                | Some(TokenKind::Return)
                | Some(TokenKind::Let)
                | Some(TokenKind::Loop)
                | Some(TokenKind::Break)
                | Some(TokenKind::Continue)
                | Some(TokenKind::Defer)
                | Some(TokenKind::Errdefer)
                | Some(TokenKind::Fn)
                | Some(TokenKind::Type)
                    if depth == 0 =>
                {
                    return false;
                }
                Some(TokenKind::Else) if depth == 0 => {
                    return true;
                }
                Some(TokenKind::LParen) | Some(TokenKind::LBracket) | Some(TokenKind::LBrace) => {
                    depth += 1;
                    stream.advance();
                }
                Some(TokenKind::RParen) | Some(TokenKind::RBracket) | Some(TokenKind::RBrace) => {
                    if depth == 0 {
                        // Hit closing delimiter without matching opening - not let-else
                        // This handles the case: `if x { let y = 1 } else { ... }`
                        // where the } is from the if block, not part of let-else
                        return false;
                    }
                    depth -= 1;
                    stream.advance();
                }
                _ => {
                    stream.advance();
                }
            }

            // Safety: don't scan too far
            if stream.position() > saved_pos + 100 {
                return false;
            }
        }
    }

    // ========================================================================
    // Adapter Methods for Sub-Parsers
    // ========================================================================
    //

    // These methods provide a clean interface for parsing expressions, types,
    // and patterns within statement contexts.

    /// Parse an expression using the hand-written parser.
    fn parse_expr_adapter(&mut self) -> ParseResult<Expr> {
        // expr.rs has been migrated to hand-written parsing
        // Just delegate to parse_expr() which is defined in expr.rs
        self.parse_expr()
    }

    /// Parse a pattern using the hand-written parser.
    fn parse_pattern_adapter(&mut self) -> ParseResult<Pattern> {
        // Use the hand-written parser defined in pattern.rs
        self.parse_pattern()
    }

    /// Parse a type using the hand-written parser.
    fn parse_type_adapter(&mut self) -> ParseResult<Type> {
        // Use the hand-written parser defined in ty.rs
        self.parse_type()
    }

    /// Advance stream past an expression.
    ///
    /// This is a heuristic approach - we scan forward until we hit a likely
    /// expression boundary (semicolon, closing delimiter, keyword, etc.)
    fn advance_past_expr(&mut self) {
        let mut depth = 0;

        loop {
            match self.stream.peek_kind() {
                None => break,
                Some(TokenKind::Semicolon) if depth == 0 => break,
                Some(TokenKind::RBrace) if depth == 0 => break,
                Some(TokenKind::Else) if depth == 0 => break,
                Some(TokenKind::LParen) | Some(TokenKind::LBracket) | Some(TokenKind::LBrace) => {
                    depth += 1;
                    self.stream.advance();
                }
                Some(TokenKind::RParen) | Some(TokenKind::RBracket) => {
                    if depth > 0 {
                        depth -= 1;
                        self.stream.advance();
                    } else {
                        break;
                    }
                }
                Some(TokenKind::Comma) if depth == 0 => break,
                _ => {
                    self.stream.advance();
                }
            }
        }
    }

    /// Advance stream past a pattern.
    fn advance_past_pattern(&mut self) {
        let mut depth = 0;

        loop {
            match self.stream.peek_kind() {
                None => break,
                Some(TokenKind::Eq) if depth == 0 => break,
                Some(TokenKind::Colon) if depth == 0 => break,
                Some(TokenKind::In) if depth == 0 => break,
                Some(TokenKind::LParen) | Some(TokenKind::LBracket) | Some(TokenKind::LBrace) => {
                    depth += 1;
                    self.stream.advance();
                }
                Some(TokenKind::RParen) | Some(TokenKind::RBracket) | Some(TokenKind::RBrace) => {
                    if depth > 0 {
                        depth -= 1;
                        self.stream.advance();
                    } else {
                        break;
                    }
                }
                _ => {
                    self.stream.advance();
                }
            }
        }
    }

    /// Advance stream past a type.
    fn advance_past_type(&mut self) {
        let mut depth = 0;

        loop {
            match self.stream.peek_kind() {
                None => break,
                Some(TokenKind::Eq) if depth == 0 => break,
                Some(TokenKind::Semicolon) if depth == 0 => break,
                Some(TokenKind::Comma) if depth == 0 => break,
                Some(TokenKind::RBrace) if depth == 0 => break,
                Some(TokenKind::LParen)
                | Some(TokenKind::LBracket)
                | Some(TokenKind::LBrace)
                | Some(TokenKind::Lt) => {
                    depth += 1;
                    self.stream.advance();
                }
                Some(TokenKind::RParen)
                | Some(TokenKind::RBracket)
                | Some(TokenKind::RBrace)
                | Some(TokenKind::Gt) => {
                    if depth > 0 {
                        depth -= 1;
                        self.stream.advance();
                    } else {
                        break;
                    }
                }
                _ => {
                    self.stream.advance();
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::FileId;
    use verum_lexer::{Lexer, Token};

    fn parse_stmt(source: &str) -> Result<Stmt, ParseError> {
        let file_id = FileId::new(0);
        let lexer = Lexer::new(source, file_id);
        let tokens: Vec<Token> = lexer.filter_map(|r| r.ok()).collect();
        let mut parser = RecursiveParser::new(&tokens, file_id);
        parser.parse_stmt()
    }

    #[test]
    fn test_empty_stmt_is_error() {
        // VCS specifies that empty statements (standalone semicolons) are E048 errors
        let result = parse_stmt(";");
        assert!(result.is_err());
    }

    #[test]
    fn test_let_stmt_simple() {
        let result = parse_stmt("let x = 42;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Let { .. }));
        }
    }

    #[test]
    fn test_let_stmt_with_type() {
        let result = parse_stmt("let x: Int = 42;");
        assert!(result.is_ok());
    }

    #[test]
    fn test_defer_stmt() {
        let result = parse_stmt("defer close(file);");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Defer(_)));
        }
    }

    #[test]
    fn test_errdefer_stmt_expr() {
        // Test errdefer with expression form
        let result = parse_stmt("errdefer file.close();");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Errdefer(_)));
        }
    }

    #[test]
    fn test_errdefer_stmt_block() {
        // Test errdefer with block form
        let result = parse_stmt("errdefer { cleanup(); log_error(); }");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Errdefer(_)));
        }
    }

    #[test]
    fn test_errdefer_stmt_simple_call() {
        // Test errdefer with a simple function call
        let result = parse_stmt("errdefer cleanup();");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Errdefer(_)));
        }
    }

    #[test]
    fn test_provide_stmt() {
        let result = parse_stmt("provide Database = db;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Provide { .. }));
            if let StmtKind::Provide { context, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Database");
            }
        }
    }

    #[test]
    fn test_provide_stmt_path() {
        let result = parse_stmt("provide FileSystem.Write = writer;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::Provide { .. }));
            if let StmtKind::Provide { context, .. } = stmt.kind {
                assert_eq!(context.as_str(), "FileSystem.Write");
            }
        }
    }

    #[test]
    fn test_provide_scope_stmt() {
        let result = parse_stmt("provide Database = db in { query_users() }");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::ProvideScope { .. }));
            if let StmtKind::ProvideScope { context, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Database");
            }
        }
    }

    #[test]
    fn test_provide_scope_stmt_complex() {
        let result = parse_stmt("provide Logger = my_logger in { log(\"test\"); process() }");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::ProvideScope { .. }));
        }
    }

    // ========================================================================
    // Provider Alias Tests (context provide with 'as' alias for multiple instances)
    // ========================================================================

    #[test]
    fn test_provide_stmt_with_alias() {
        // Test provide with alias: provide Database as source = db;
        let result = parse_stmt("provide Database as source = db;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            if let StmtKind::Provide { context, alias, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Database");
                assert!(alias.is_some());
                assert_eq!(alias.unwrap().as_str(), "source");
            } else {
                panic!("Expected Provide statement");
            }
        }
    }

    #[test]
    fn test_provide_stmt_with_alias_complex_value() {
        // Test provide with alias and complex value expression
        // Note: Verum uses `.` for path access, not `::`
        let result = parse_stmt("provide Database as target = PostgresHandler.connect(url);");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            if let StmtKind::Provide { context, alias, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Database");
                assert!(alias.is_some());
                assert_eq!(alias.unwrap().as_str(), "target");
            } else {
                panic!("Expected Provide statement");
            }
        }
    }

    #[test]
    fn test_provide_stmt_without_alias() {
        // Ensure non-aliased provide still works
        let result = parse_stmt("provide Logger = console_logger;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            if let StmtKind::Provide { context, alias, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Logger");
                assert!(alias.is_none());
            } else {
                panic!("Expected Provide statement");
            }
        }
    }

    #[test]
    fn test_provide_scope_with_alias() {
        // Test block-scoped provide with alias
        let result = parse_stmt("provide Database as backup = db in { backup_data() }");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            if let StmtKind::ProvideScope { context, alias, .. } = stmt.kind {
                assert_eq!(context.as_str(), "Database");
                assert!(alias.is_some());
                assert_eq!(alias.unwrap().as_str(), "backup");
            } else {
                panic!("Expected ProvideScope statement");
            }
        }
    }

    #[test]
    fn test_provide_path_with_alias() {
        // Test path-based context with alias
        let result = parse_stmt("provide FileSystem.Write as logs = log_writer;");
        assert!(result.is_ok());
        if let Ok(stmt) = result {
            if let StmtKind::Provide { context, alias, .. } = stmt.kind {
                assert_eq!(context.as_str(), "FileSystem.Write");
                assert!(alias.is_some());
                assert_eq!(alias.unwrap().as_str(), "logs");
            } else {
                panic!("Expected Provide statement");
            }
        }
    }

    // ========================================================================
    // Let-else Tests
    // ========================================================================

    #[test]
    fn test_let_else_basic() {
        // Basic let-else statement
        let result = parse_stmt("let Some(value) = maybe else { return; };");
        assert!(
            result.is_ok(),
            "Failed to parse let-else: {:?}",
            result.err()
        );
        if let Ok(stmt) = result {
            assert!(
                matches!(stmt.kind, StmtKind::LetElse { .. }),
                "Expected LetElse, got {:?}",
                stmt.kind
            );
        }
    }

    #[test]
    fn test_let_else_ok_pattern() {
        let result = parse_stmt("let Ok(data) = result else { return default(); };");
        assert!(
            result.is_ok(),
            "Failed to parse let-else: {:?}",
            result.err()
        );
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::LetElse { .. }));
        }
    }

    #[test]
    fn test_let_else_complex_pattern() {
        let result = parse_stmt(
            r#"let Some(Point { x, y }) = maybe_point else { panic("Expected point"); };"#,
        );
        assert!(
            result.is_ok(),
            "Failed to parse let-else: {:?}",
            result.err()
        );
        if let Ok(stmt) = result {
            assert!(matches!(stmt.kind, StmtKind::LetElse { .. }));
        }
    }
}
