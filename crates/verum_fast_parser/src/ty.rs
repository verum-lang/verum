//! Type parser for Verum using hand-written recursive descent.
//!
//! This module implements parsing for all Verum types, including:
//! - Primitive types (Int, Float, Bool, Text, Char)
//! - Compound types (tuples, arrays, functions)
//! - Refinement types: `Int{> 0}`, `Text{is_email(it)}`
//! - Generic types: `List<T>`, `HashMap<K, V>`
//! - References: `&T` (CBGR), `&checked T`, `&unsafe T`
//! - Function types: `fn(A, B) -> C`

use verum_ast::ffi::CallingConvention;
use verum_ast::ty::{
    GenericParamKind, KindAnnotation, Lifetime, WherePredicate, WherePredicateKind,
};
use verum_ast::{
    ContextList, ContextRequirement, GenericParam, Ident, Path, RefinementPredicate, Type,
    TypeKind, WhereClause, ty::*,
};
use verum_common::{Heap, List, Maybe, Text};
use verum_lexer::{Token, TokenKind};

use crate::error::{ErrorCode, ParseError, ParseErrorKind};
use crate::parser::{ParseResult, RecursiveParser};

/// Undelimited quantifiers own their trailing dot and guard. Nested generic
/// arguments, tuple fields and function parameters use ordinary parsing.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeBoundary {
    Ordinary,
    Quantifier,
}

/// A comma after the first parenthesized type distinguishes a tuple from grouping.
#[derive(Clone, Copy)]
enum BindingScope {
    Predicate,
    LaterInputs,
    FirstParenthesized,
}

/// Minimum binding power for expressions inside generic args.
/// Must be > 10 to exclude shift operators `<<` (10) and
/// `>>` (10) which would consume the closing `>>`/`>` as
/// a right-shift operator. Comparison operators `<`/`>`
/// have BP 6, arithmetic has BP ≤ 13, so BP 11 is the
/// sweet spot: allows +, -, *, /, % but blocks << and >>.
const GENERIC_ARG_MIN_BP: u8 = 11;

impl<'a> RecursiveParser<'a> {
    /// Parse a type expression.
    ///
    /// This is the main entry point for type parsing.
    pub fn parse_type(&mut self) -> ParseResult<Type> {
        self.parse_type_impl(true, false, true)
    }

    /// Parse a type without refinement predicates.
    /// Used in contexts where { } is not a refinement (e.g., implement blocks).
    pub fn parse_type_no_refinement(&mut self) -> ParseResult<Type> {
        self.parse_type_impl(false, false, true)
    }

    /// Parse a type that may have a refinement, but check lookahead to avoid
    /// consuming a function/impl body brace.
    ///
    /// This is used for return types in functions, predicates, and impl methods where:
    /// - `fn abs(x: Int) -> Int{>= 0} { body }` should parse the refinement
    /// - `fn is_even(n: Int) -> Bool { body }` should NOT consume the body brace as refinement
    ///
    /// The key: refinements can only appear if there's content inside the braces that looks
    /// like a predicate (starts with comparison operator, or is an expression).
    /// Kind of the token that FOLLOWS the brace group starting at the
    /// current position (the opening `{` must already be consumed).
    ///
    /// Bounded by `SCAN_CAP` tokens: a refinement predicate is a single
    /// expression, so a group that does not close within the cap is a
    /// function body, and `None` makes the caller decide that way.
    fn kind_after_brace_group(&self) -> Option<TokenKind> {
        const SCAN_CAP: usize = 4096;
        let mut depth: usize = 1;
        let mut i: usize = 0;
        while i < SCAN_CAP {
            match self.stream.peek_nth(i).map(|t| &t.kind) {
                None => return None,
                Some(TokenKind::LBrace) => depth += 1,
                Some(TokenKind::RBrace) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.stream.peek_nth(i + 1).map(|t| t.kind.clone());
                    }
                }
                _ => {}
            }
            i += 1;
        }
        None
    }

    /// Does a brace group after a DECLARATION return type carry a
    /// refinement?
    ///
    /// The grammar makes a `function_def`'s body mandatory
    /// (`grammar/verum.ebnf`: `function_def ... , function_body ;`) and
    /// ends a protocol signature with `;`. So the group is a refinement
    /// exactly when the signature CONTINUES after it — with the body,
    /// with `;`, or with a signature clause. Otherwise the group IS the
    /// body. Whitespace-independent and name-independent.
    ///
    /// This replaces a stack of name-based guesses in signature
    /// position: `it` followed by `.` was a refinement, any other
    /// identifier was a body, `self` was always a body, `result`
    /// followed by `.` was a body "since method call chains are more
    /// common". Those guesses REJECTED legal programs — a function
    /// whose body began with a parameter named `it`
    /// (`fn f(it: Int) -> Int { it.abs() }`) failed with "expected `{`
    /// to start function body", which is how T0708's acceptance repro
    /// read as a type-system failure.
    ///
    /// CAST contexts must NOT use this: after `x as Int{> 0}` the
    /// stream continues with arbitrary expression syntax — in
    /// `let y = match x as Int { .. };` the token after the group is
    /// `;`, which here means "refinement" and there would mean
    /// "the match lost its body".
    fn brace_group_is_refinement(&self) -> bool {
        match self.kind_after_brace_group() {
            // `-> Int{it > 0} { body }` — the body follows.
            Some(TokenKind::LBrace) => true,
            // `fn f() -> Int{it > 0};` — protocol / declaration form.
            Some(TokenKind::Semicolon) => true,
            // Signature clauses may sit between refinement and body:
            // `-> Int{it > 0} using [Log] { .. }`. The set is read off
            // the grammar (`function_contract_clause`, `context_clause`,
            // `generic_where_clause`, `throws_clause`), not guessed.
            // `@ghost requires ...` is deliberately NOT in it: a body is
            // very often followed by the next item's `@test`/`@derive`
            // attribute, and no source in the tree writes a refinement
            // ahead of a clause at all (measured: zero occurrences).
            Some(TokenKind::Using)
            | Some(TokenKind::Where)
            | Some(TokenKind::Requires)
            | Some(TokenKind::Ensures)
            | Some(TokenKind::Throws)
            | Some(TokenKind::Decreases) => true,
            // `theorem t() -> Int{> 0}: true { … }` — in a THEOREM the
            // statement follows the return type, so a `:` after the group
            // also means the signature continues and the group was a
            // refinement. A function signature has no `:` in this position,
            // so the arm cannot fire there. Added with
            // `parse_theorem_return_type` (A85): without it, giving the
            // theorem a signature context would have turned a REAL refinement
            // into a body — which is what that fix's own negative control
            // asks about.
            Some(TokenKind::Colon) => true,
            // Anything else (EOF, the next item, the `}` closing an
            // impl/protocol block): the group was the body.
            _ => false,
        }
    }

    /// Return type of a THEOREM: a declaration return type, but `:`
    /// introduces the PROPOSITION rather than a sigma type.
    ///
    /// `theorem_tail` (`grammar/verum.ebnf`) makes `[ '->' , type_expr ]`
    /// optional and INDEPENDENT of the statement, so a theorem may carry a
    /// return type, no statement, and a proof body. The theorem parser used
    /// `parse_type_no_sigma`, which is not a SIGNATURE context — so the body
    /// brace was read as a refinement on the return type. Measured
    /// 2026-09-05: `theorem t() { proof by simp }` parses with no statement
    /// at all, and `theorem t() -> Int { proof by simp }` gave
    /// `unexpected keyword 'by'` — the `by` inside what the parser had taken
    /// for a refinement predicate. Adding a statement rescued it
    /// (`theorem t() -> Int: true { … }`), which is what placed the defect on
    /// the return type rather than on theorems or on proof bodies. See A85.
    ///
    /// `brace_group_is_refinement` already answers this correctly: a group is
    /// a refinement exactly when the signature CONTINUES after it, and after
    /// a theorem's proof body nothing does.
    pub fn parse_theorem_return_type(&mut self) -> ParseResult<Type> {
        // LOOKAHEAD ON. The signature-context branch lives behind
        // `use_lookahead`, and passing `false` here (copied from
        // `parse_type_no_sigma`) left `signature_ctx` inert — measured: the
        // return-type-only case still failed while the other three passed.
        // Sigma stays OFF: a theorem's `:` introduces the proposition.
        self.parse_type_impl_ctx(true, true, false, true, TypeBoundary::Ordinary)
    }

    /// Type in a declaration signature: return types and associated defaults
    /// share explicit refinement syntax and a declaration-owned `where`. Same as
    /// [`Self::parse_type_with_lookahead`], but the refinement-vs-body
    /// question is answered deterministically instead of by name.
    pub fn parse_signature_type(&mut self) -> ParseResult<Type> {
        self.parse_type_impl_ctx(true, true, true, true, TypeBoundary::Ordinary)
    }

    /// Expression-context `type_expr`, including refinements but not a sigma
    /// binding. A trailing colon belongs to the surrounding expression grammar,
    /// for example the format specifier in `f"{value as Int:04x}"`.
    pub fn parse_type_with_lookahead(&mut self) -> ParseResult<Type> {
        self.parse_type_impl(true, true, false)
    }

    /// Parse a type without sigma type interpretation.
    /// Used in where clause contexts where `T: Bound` is a type bound, not a sigma type.
    /// This prevents `where type T: Clone` from being parsed as a sigma type.
    pub fn parse_type_no_sigma(&mut self) -> ParseResult<Type> {
        self.parse_type_impl(true, false, false)
    }

    /// Use the common type parser, retaining the quantifier's outer boundary.
    pub fn parse_type_for_quantifier(&mut self) -> ParseResult<Type> {
        self.parse_type_impl_ctx(true, false, false, false, TypeBoundary::Quantifier)
    }

    fn parse_type_impl(
        &mut self,
        allow_refinement: bool,
        use_lookahead: bool,
        allow_sigma: bool,
    ) -> ParseResult<Type> {
        self.parse_type_impl_ctx(
            allow_refinement,
            use_lookahead,
            allow_sigma,
            false,
            TypeBoundary::Ordinary,
        )
    }

    /// `signature_ctx` marks a DECLARATION return type, where the body
    /// is mandatory and the refinement question is decidable — see
    /// `brace_group_is_refinement`.
    fn parse_type_impl_ctx(
        &mut self,
        allow_refinement: bool,
        use_lookahead: bool,
        allow_sigma: bool,
        signature_ctx: bool,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        self.enter_recursion()?;
        let result = self.parse_type_impl_inner(
            allow_refinement,
            use_lookahead,
            allow_sigma,
            signature_ctx,
            boundary,
        );
        self.exit_recursion();
        result
    }

    fn parse_type_impl_inner(
        &mut self,
        allow_refinement: bool,
        use_lookahead: bool,
        allow_sigma: bool,
        signature_ctx: bool,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Try to parse sigma-type first: name: Type where expr
        // This must be parsed before general types because it's more specific
        // Use lookahead to avoid infinite recursion: check for "Ident : " pattern
        // Skip sigma parsing in where clause contexts where `T: Bound` is a type bound
        if allow_sigma && self.looks_like_sigma_type() {
            return self.parse_sigma_type();
        }

        // Parse base type
        let base = self.parse_base_type(boundary)?;

        self.parse_type_tail(
            base,
            start_pos,
            allow_refinement,
            use_lookahead,
            signature_ctx,
            boundary,
        )
    }

    /// Parse suffixes after the base has completed, so their temporaries do
    /// not remain on the stack while parsing a nested base type.
    fn parse_type_tail(
        &mut self,
        mut base: Type,
        start_pos: usize,
        allow_refinement: bool,
        use_lookahead: bool,
        signature_ctx: bool,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        // Check for capability-restricted type: Type with [Capabilities]
        // Capability-restricted types: `Type with [Cap1, Cap2]` restricts a context
        // to a subset of its capabilities (e.g., `Database with [Read]` allows only reads)
        //

        // This must be checked before refinements because:
        // - `Database with [Read]` is a capability type
        // - `Database{is_connected}` is a refinement type
        // - `Database with [Read]{is_connected}` is a capability type with refinement
        if self.stream.check(&TokenKind::With) {
            self.stream.advance(); // consume 'with'
            let capabilities = self.parse_capability_list()?;
            let span = self.stream.make_span(start_pos);
            base = Type::new(
                TypeKind::CapabilityRestricted {
                    base: Box::new(base),
                    capabilities,
                },
                span,
            );
        }
        // E077: Capability syntax without 'with' keyword: `Database [Read]` instead of `Database with [Read]`
        // Detect when a type is followed directly by `[` which looks like a capability list
        // NOTE: Skip this check when use_lookahead is true (return type context), because
        // `[...]` after a return type can be context requirements: `fn foo() -> Text [IO] { }`
        else if !use_lookahead && self.stream.check(&TokenKind::LBracket) {
            // Look ahead to see if this looks like a capability list (identifier followed by , or ])
            // This helps distinguish from array indexing or other syntax
            let pos = self.stream.position();
            self.stream.advance(); // consume [
            let looks_like_capability = matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Ident(_)) | Some(TokenKind::RBracket)
            );
            self.stream.reset_to(pos); // restore position
            if looks_like_capability {
                return Err(ParseError::capability_no_with(
                    self.stream.make_span(start_pos),
                ));
            }
        }

        // Apply refinement predicate if present: Type{...} or Type where ...
        // Only if refinements are allowed in this context
        // Note: We need to distinguish `Type where predicate` (refinement) from declaration-level where clauses
        //

        // IMPORTANT: When use_lookahead is true (for function/impl return types), we DON'T allow
        // `where` refinements because `where` after a return type is almost always a generic where clause:
        // - `fn foo() -> Vec<U> where F: Fn(T) -> U { ... }` - generic where clause, not refinement
        // - `type Pos is Int where x > 0;` - refinement where clause (but not in return type context)
        //

        // EXCEPTION: Lambda refinements like `where |x| x > 0` are ALWAYS refinements, never generic
        // where clauses, because generic where clauses don't have lambda syntax. So we allow them.
        //

        // So `where` refinements are only allowed when:
        // 1. use_lookahead is false (type alias context), OR
        // 2. The where is followed by a lambda: where |x| expr
        let has_where_refinement =
            boundary == TypeBoundary::Ordinary && self.stream.check(&TokenKind::Where) && {
                // Check if it's a refinement `where` or a declaration-level where clause
                // If next token is `meta` or `type`, it's a declaration-level where clause
                // Note: `where value` and `where ensures` are handled in refinement parsing
                let is_declaration_where = matches!(
                    self.stream.peek_nth(1).map(|t| &t.kind),
                    Some(TokenKind::Meta) | Some(TokenKind::Type) | Some(TokenKind::Ensures)
                );

                // If it's a declaration-level where clause, don't treat as refinement
                if is_declaration_where {
                    false
                } else {
                    // Check if it's a lambda refinement: where |x| expr
                    let is_lambda_refinement = matches!(
                        self.stream.peek_nth(1).map(|t| &t.kind),
                        Some(TokenKind::Pipe)
                    );

                    // Allow if: not using lookahead, OR it's a lambda refinement
                    !use_lookahead || is_lambda_refinement
                }
            };

        if allow_refinement && (self.stream.check(&TokenKind::LBrace) || has_where_refinement) {
            // For `where` refinements, we can parse directly without lookahead
            // because `where` is unambiguous (we already checked it's not `where meta` or `where type`)
            if has_where_refinement {
                let predicate = self.parse_refinement_predicate()?;
                let span = self.stream.make_span(start_pos);
                return Ok(Type::new(
                    TypeKind::Refined {
                        base: Box::new(base),
                        predicate: Box::new(predicate),
                    },
                    span,
                ));
            }

            // For `{` braces, we need lookahead if requested
            // If use_lookahead is true, we need to be more careful.
            // We want to parse refinements like `Int{>= 0}` but not consume
            // function/impl body braces.
            //

            // Strategy: Look ahead into the braces to see if it looks like a refinement.
            // Refinements start with:
            // - Comparison operators: >, <, >=, <=, ==, !=
            // - Identifiers (function calls or variable names)
            // - Pipe (lambda syntax: where |x| ...)
            //

            // Function bodies start with:
            // - Statements (let, if, return, loop, etc.)
            // - Block expressions
            // - RBrace (empty body)

            if use_lookahead {
                let checkpoint = self.stream.position();

                // Peek ahead: is the next token after { indicative of a refinement?
                self.stream.advance(); // consume {

                // DECLARATION return type: decidable — see
                // `brace_group_is_refinement`. Cast contexts fall
                // through to the token heuristic below, which is the
                // best available answer where nothing follows the group
                // to disambiguate it.
                let looks_like_refinement = if signature_ctx {
                    match self.stream.peek_kind() {
                        // Empty braces: an empty body, never a predicate.
                        Some(TokenKind::RBrace) => false,
                        // Statement keywords can only open a body —
                        // answer without scanning (the hot path).
                        Some(TokenKind::Let)
                        | Some(TokenKind::If)
                        | Some(TokenKind::Return)
                        | Some(TokenKind::Loop)
                        | Some(TokenKind::While)
                        | Some(TokenKind::For)
                        | Some(TokenKind::Match)
                        | Some(TokenKind::Break)
                        | Some(TokenKind::Continue) => false,
                        Some(_) => self.brace_group_is_refinement(),
                        None => false,
                    }
                } else {
                    match self.stream.peek_kind() {
                        // Empty braces: could be empty body {}, definitely not a refinement
                        Some(TokenKind::RBrace) => false,
                        // Comparison operators: definitely a refinement {>= 0}, {< 100}
                        Some(TokenKind::Gt)
                        | Some(TokenKind::Lt)
                        | Some(TokenKind::GtEq)
                        | Some(TokenKind::LtEq)
                        | Some(TokenKind::EqEq)
                        | Some(TokenKind::BangEq) => true,
                        // Negation operator: could be refinement {!it.starts_with('/')}
                        // or function body { !foo() }
                        // Only treat as refinement if the token after ! is 'it'
                        Some(TokenKind::Bang) => {
                            // Look at what follows the !
                            match self.stream.peek_nth(1).map(|t| &t.kind) {
                                Some(TokenKind::Ident(name)) if name.as_str() == "it" => true,
                                _ => false, // Conservatively assume function body for { !foo() }, { !true }, etc.
                            }
                        }
                        // Statement keywords: definitely a function body
                        Some(TokenKind::Let)
                        | Some(TokenKind::If)
                        | Some(TokenKind::Return)
                        | Some(TokenKind::Loop)
                        | Some(TokenKind::While)
                        | Some(TokenKind::For)
                        | Some(TokenKind::Match)
                        | Some(TokenKind::Break)
                        | Some(TokenKind::Continue) => false,
                        // Identifiers are tricky. In practice:
                        // - Refinements: {is_valid(it)}, {it > 0}
                        // - Function bodies: {x + y}, {n % 2 == 0}, { x }
                        //

                        // Conservative approach: assume identifier = function body
                        // Only treat as refinement if followed immediately by `(`
                        // (indicating a predicate call like {is_valid(it)})
                        //

                        // Note: {foo} could be either a refinement or a function body.
                        // In function return type context, it's more likely a function body,
                        // so we treat it conservatively as a function body.
                        // Handle 'result' keyword for return type refinements like Int{result > 0}
                        // Note: 'result' is lexed as TokenKind::Result (a keyword), not as an identifier
                        Some(TokenKind::Result) => {
                            match self.stream.peek_nth(1).map(|t| &t.kind) {
                                // Comparison operators suggest refinement predicates
                                Some(TokenKind::Gt)
                                | Some(TokenKind::Lt)
                                | Some(TokenKind::GtEq)
                                | Some(TokenKind::LtEq)
                                | Some(TokenKind::EqEq)
                                | Some(TokenKind::BangEq) => true,
                                // Logical operators
                                Some(TokenKind::AmpersandAmpersand) | Some(TokenKind::PipePipe) => {
                                    true
                                }
                                // Pattern matching: {result is Some => ...}
                                Some(TokenKind::Is) => true,
                                // result.xxx is ambiguous: could be refinement {result.len() > 0}
                                // or function body {result.map(|x| x + 1)}. In return type context,
                                // treat as function body since method call chains are more common.
                                // Users should write `result > 0` for simple refinements.
                                Some(TokenKind::Dot) => false,
                                _ => false,
                            }
                        }
                        // Handle 'self' for tuple/struct refinements like (Int, Int) { self.0 <= self.1 }
                        //

                        // IMPORTANT: In return type context (use_lookahead=true), `{ self ... }` is
                        // almost always a function body, not a refinement:
                        // - `fn method(&self) -> Bool { self == other }` - function body
                        // - `fn method(&self) -> Bool { self.x >= 0 }` - function body
                        //

                        // Refinements on return types use `it` or `result`, not `self`:
                        // - `fn foo() -> Int { it > 0 }` - refinement
                        // - `fn foo() -> Int { result >= 0 }` - refinement
                        //

                        // Type alias contexts (use_lookahead=false) can have `self` refinements:
                        // - `type Pos is (Int, Int) { self.0 >= 0 && self.1 >= 0 };`
                        //

                        // Since we're in use_lookahead=true context here, always treat { self ... }
                        // as a function body to avoid the confusing parse error where the function
                        // body is consumed as a refinement type.
                        Some(TokenKind::SelfValue) => false,
                        Some(TokenKind::Ident(name)) => {
                            // VERY conservative heuristic: Only treat as refinement if it's explicitly using 'it'
                            // This avoids false positives like `Bool { x > 0 }` (function body) vs `Int{it > 0}` (refinement)
                            //

                            // Refinements typically use the implicit `it` variable: {it > 0}, {it.contains('@')}
                            // For 'result', it's handled as TokenKind::Result above (lexed as a keyword)
                            // Function bodies use parameter names: {x > 0}, {n % 2 == 0}
                            //

                            // If the identifier is 'it', check the next token:
                            if name.as_str() == "it" {
                                match self.stream.peek_nth(1).map(|t| &t.kind) {
                                    Some(TokenKind::Dot) => true, // Method call: {it.contains}
                                    // Comparison operators suggest refinement predicates
                                    Some(TokenKind::Gt)
                                    | Some(TokenKind::Lt)
                                    | Some(TokenKind::GtEq)
                                    | Some(TokenKind::LtEq)
                                    | Some(TokenKind::EqEq)
                                    | Some(TokenKind::BangEq) => true,
                                    // Logical operators
                                    Some(TokenKind::AmpersandAmpersand)
                                    | Some(TokenKind::PipePipe) => true,
                                    // Pattern matching: {it is Some => ...}
                                    Some(TokenKind::Is) => true,
                                    _ => false,
                                }
                            } else {
                                // Not 'it' - conservatively assume function body
                                false
                            }
                        }
                        // Other tokens: conservatively assume function body
                        _ => false,
                    }
                };

                // Reset to before the {
                self.stream.reset_to(checkpoint);

                if looks_like_refinement {
                    // Parse as refinement
                    let predicate = self.parse_refinement_predicate()?;
                    let span = self.stream.make_span(start_pos);
                    return Ok(Type::new(
                        TypeKind::Refined {
                            base: Box::new(base),
                            predicate: Box::new(predicate),
                        },
                        span,
                    ));
                }
                // Otherwise, don't consume the { - it's a function body
            } else {
                // No lookahead: just parse the refinement normally
                let predicate = self.parse_refinement_predicate()?;
                let span = self.stream.make_span(start_pos);
                return Ok(Type::new(
                    TypeKind::Refined {
                        base: Box::new(base),
                        predicate: Box::new(predicate),
                    },
                    span,
                ));
            }
        }

        Ok(base)
    }

    /// Check if the current position looks like a sigma-type pattern: `name: Type where expr`
    /// Uses lookahead to avoid consuming tokens. Returns true only if we see `Ident :` or `result :` pattern.
    fn looks_like_sigma_type(&self) -> bool {
        // Check for: (Ident | result) Colon ... pattern
        // This distinguishes sigma types from regular path types
        // Note: `result` is a keyword used in sigma types like `-> result: Int where result > 0`
        // A keyword-like token is admitted as a CANDIDATE here, not as a
        // decision. `parse_sigma_type` consumes the name with
        // `consume_ident_or_keyword`, whose accept set is the narrow
        // contextual one. A refused name reports that grammar error.
        // Duplicating the consumer's accept set here would create two
        // keyword lists that can drift apart.
        //
        // T1091: before this, the guard accepted only `Ident` and
        // `result`, which made the tuple-slot label the strictest name
        // position in the language: `{ stage: Int }` parsed and
        // `A(stage: Int)` did not, for the same word. grammar/verum.ebnf
        // (tuple_slot) records the measured table and names the
        // mechanism — these words are lexer TOKENS, not identifiers,
        // and positions differ only in how many insist on `Ident`.
        let is_name = matches!(
            self.stream.peek().map(|t| &t.kind),
            Some(TokenKind::Ident(_)) | Some(TokenKind::Result)
        ) || self
            .stream
            .peek()
            .map(|t| t.kind.is_keyword_like())
            .unwrap_or(false);
        let is_colon = matches!(
            self.stream.peek_nth(1).map(|t| &t.kind),
            Some(TokenKind::Colon)
        );

        is_name && is_colon
    }

    /// Parse a sigma-type: name: Type where expr
    /// Sigma-type (dependent pair): `name: Type where predicate`
    /// Rule 3 of the Five Binding Rules: sigma-type form is canonical for dependent types.
    /// Three equivalent refinement forms: inline `T{pred}`, declarative `T where pred`,
    /// and sigma `n: T where f(n)`. The sigma form binds a name visible in the predicate.
    ///
    /// Per the three forms share a single AST node: this emits
    /// `TypeKind::Refined` with the binder carried as `predicate.binding`.
    pub fn parse_sigma_type(&mut self) -> ParseResult<Type> {
        self.parse_binding_type(BindingScope::Predicate)
    }

    /// A named telescope input remains in scope after its own domain.
    fn parse_binding_type(&mut self, scope: BindingScope) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Parse: name : Type where expr
        // Note: name can be an identifier or the `result` keyword
        // `consume_ident_or_keyword` is what a RECORD FIELD uses
        // (decl.rs, parse_record_field). Using it here makes the two
        // name positions agree exactly — no wider, no narrower — which
        // is what the asymmetry recorded in grammar/verum.ebnf asks for:
        // a word usable as `{ w: Int }` is now equally usable as
        // `A(w: Int)`, and the fully reserved words (`in`, `private`,
        // `move`) stay refused in BOTH, because the consumer refuses
        // them in both. It also subsumes the `result` special case that
        // stood here: the consumer already maps TokenKind::Result to
        // "result". (T1091)
        let name_span = self.stream.current_span();
        let name = Ident::new(self.consume_ident_or_keyword()?, name_span);

        self.stream.expect(TokenKind::Colon)?;
        // Parse base type without allowing refinements (to avoid consuming the 'where' clause)
        let base = self.parse_type_no_refinement()?;

        // E081: Detect and reject chained colon syntax like `Item: Display: Clone`
        // This happens when the base type is itself a sigma type without wrapping parens.
        // Valid: `inner: (n: Int, data: [Int])` - nested sigma wrapped in parens
        // Invalid: `Item: Display: Clone` - chained colons without parens
        //

        // Post-canonicalisation : the sigma surface form lowers to
        // `TypeKind::Refined` with `predicate.binding = Some(name)`, so the
        // chain-of-colons detector looks for a refined node whose binding is
        // a `Some` — that means the inner was itself a sigma binding.
        if let TypeKind::Refined { predicate, .. } = &base.kind {
            if matches!(predicate.binding, Maybe::Some(_)) {
                return Err(ParseError::unclosed_constraint_generic(base.span));
            }
        }

        let predicate = if self.stream.consume(&TokenKind::Where).is_some() {
            Some(self.parse_expr()?)
        } else {
            None
        };
        let binds_later = match scope {
            BindingScope::Predicate => false,
            BindingScope::LaterInputs => true,
            BindingScope::FirstParenthesized => self.stream.check(&TokenKind::Comma),
        };
        let domain = if predicate.is_some() || !binds_later {
            let expression = predicate.unwrap_or_else(|| {
                let span = self.stream.current_span();
                verum_ast::Expr::new(
                    verum_ast::ExprKind::Literal(verum_ast::Literal::bool(true, span)),
                    span,
                )
            });
            let predicate_span = expression.span;
            Type::new(
                TypeKind::Refined {
                    base: Heap::new(base),
                    predicate: Heap::new(RefinementPredicate::with_binding(
                        expression, Some(name.clone()), predicate_span,
                    )),
                },
                self.stream.make_span(start_pos),
            )
        } else {
            base
        };
        if binds_later {
            Ok(Type::new(
                TypeKind::CallableInput { name, domain: Heap::new(domain) },
                self.stream.make_span(start_pos),
            ))
        } else {
            Ok(domain)
        }
    }

    /// Parse a base type (without refinements).
    fn parse_base_type(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        if self.descriptor_projections && self.stream.consume(&TokenKind::ColonColon).is_some() {
            return self.parse_descriptor_projection(start_pos);
        }

        // Type lambda: |x| TypeExpr or |x, y| TypeExpr
        // Used in dependent type positions: Sigma<A, |a| B(a)>
        // Try to parse as type lambda first; if it fails, report the original error.
        if self.stream.check(&TokenKind::Pipe) {
            return self.parse_type_lambda(boundary);
        }

        // Atomic type construction completes before any recursive production.
        if let Some(atomic) = self.parse_atomic_type() {
            return Ok(atomic);
        }

        // Protocol types: impl Display + Debug, dyn Display + Debug
        // Note: `impl` is a contextual keyword (lexed as Ident), not TokenKind::Implement
        if self.stream.check(&TokenKind::Implement) {
            return self.parse_protocol_type();
        }

        if self.is_ident()
            && let Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) = self.stream.peek()
        {
            if name.as_str() == "impl" {
                return self.parse_protocol_type();
            }
            if name.as_str() == "dyn" {
                return self.parse_protocol_type();
            }
            if name.as_str() == "GenRef" {
                return self.parse_genref_type();
            }
            // Existential type: some T: Bound or some T: Bound1 + Bound2
            // Existential type: `some T: Bound` — opaque type implementing given protocol bounds
            if name.as_str() == "some" {
                return self.parse_existential_type();
            }
            // Path type: Path<A>(a, b) — propositional equality path.
            // Grammar: path_type_expr = 'Path' , type_args , '(' , expression , ',' , expression , ')' ;
            // `Path` is NOT a keyword — it's a context-sensitive identifier,
            // matching Verum's philosophy of 3 reserved keywords only.
            if name.as_str() == "Path" {
                if let Some(TokenKind::Lt) = self.stream.peek_nth(1).map(|t| t.kind.clone()) {
                    return self.parse_path_type_expr(start_pos);
                }
            }

            // Universe type: Type, Type(0), Type(1), Type(u)
            // Grammar: universe_type = 'Type' , [ '(' , universe_level , ')' ] ;
            // `Type` alone is Type(0), `Type(N)` is a concrete universe level,
            // `Type(u)` is a universe level variable for universe polymorphism.
            //

            // We parse `Type` as a universe type when:
            // - It's `Type` followed by `(` (explicit level annotation)
            // - It's `Type` NOT followed by `<` or `.` (bare Type = Type(0))
            // If followed by `<` or `.`, it falls through to path_type for backward compat.
            if name.as_str() == "Type" {
                // Check what follows: `Type(...)` or bare `Type`
                let next = self.stream.peek_nth(1).map(|t| t.kind.clone());
                match next {
                    // Type(N) or Type(u) — universe with explicit level
                    Some(TokenKind::LParen) => {
                        return self.parse_universe_type();
                    }
                    // Type<...> — generic path type, fall through
                    Some(TokenKind::Lt) => {}
                    // Type.Foo — associated/path type, fall through
                    Some(TokenKind::Dot) if boundary == TypeBoundary::Ordinary => {}
                    // Bare `Type` — universe Type(0)
                    _ => {
                        return self.parse_universe_type();
                    }
                }
            }
        }

        if self.stream.check(&TokenKind::Pure) {
            let start = self.stream.position();
            self.stream.advance();
            let function = self.parse_function_type(None, boundary)?;
            return Ok(Type::new(TypeKind::PureCallable(Heap::new(function)), self.stream.make_span(start)));
        }

        // Async function type: async fn(A, B) -> C
        // Both synchronous and asynchronous function types retain the bare return type.
        // Preserve async as a callable property; the output remains C.
        // Also handles async protocol bounds: async FnOnce(), async Iterator, etc.
        if self.stream.check(&TokenKind::Async) {
            // Look ahead: if next is 'fn', parse as async function type
            // Otherwise, treat 'async' as a modifier on a protocol bound (async FnOnce, etc.)
            if matches!(
                self.stream.peek_nth(1).map(|t| &t.kind),
                Some(TokenKind::Fn)
            ) {
                return self.parse_async_function_type(boundary);
            } else if matches!(self.stream.peek_nth(1).map(|token| &token.kind), Some(TokenKind::Pure)) {
                return Err(ParseError::invalid_syntax(
                    "a pure function type cannot also be async", self.stream.current_span(),
                ));
            } else if matches!(
                self.stream.peek_nth(1).map(|t| &t.kind),
                Some(TokenKind::Async)
            ) {
                // E018: Duplicate async keyword is not allowed
                return Err(ParseError::invalid_syntax(
                    "duplicate `async` keyword is not allowed",
                    self.stream.current_span(),
                ));
            } else {
                // async TraitName(...) - skip 'async' modifier and parse as regular type
                // The async qualifier is treated as an annotation on the bound
                // e.g., `async FnOnce()` is parsed as `FnOnce()` with async semantics
                self.stream.advance(); // consume 'async'
                return self.parse_type_impl_ctx(false, false, true, false, boundary);
            }
        }

        // Function type: fn(A, B) -> C or extern "C" fn(A, B) -> C
        if self.stream.check(&TokenKind::Fn) {
            return self.parse_function_type(Maybe::None, boundary);
        }

        // Extern function pointer type: extern "C" fn(A, B) -> C
        if self.stream.check(&TokenKind::Extern) {
            return self.parse_extern_function_type(boundary);
        }

        // Grouped type, unit, or tuple.
        if self.stream.check(&TokenKind::LParen) {
            return self.parse_tuple_type();
        }

        // Array or slice type: [T; N] or [T]
        if self.stream.check(&TokenKind::LBracket) {
            return self.parse_array_or_slice_type();
        }

        // Reference types: &T, &mut T, &checked T, &unsafe T, %T, *const T, *mut T
        // Also check for StarStar to handle double pointers: **T
        // Also check for AmpersandAmpersand to handle double references: &&T
        if self.stream.check_any(&[
            TokenKind::Ampersand,
            TokenKind::Percent,
            TokenKind::Star,
            TokenKind::StarStar,
            TokenKind::AmpersandAmpersand,
        ]) {
            return self.parse_reference_type(boundary);
        }

        // Dependent type meta prefix: meta T, meta Nat, meta K
        // Used in dependent type contexts for compile-time type-level values.
        // Example: fn take<T>(k: meta K) -> SizedList<T, K>
        if self.stream.check(&TokenKind::Meta) {
            return self.parse_meta_carrier_type(start_pos, boundary);
        }

        // Meta type: @Expr, @TokenStream, @Type, etc.
        // Used in staged metaprogramming: meta fn foo() -> @Expr { ... }
        // The @ prefix indicates a compile-time meta type.
        if self.stream.check(&TokenKind::At) {
            return self.parse_meta_type();
        }

        // Anonymous record type: { field: Type, ... }
        // Grammar: record_type = '{' , field_list , '}' ;
        // Note: This must be checked BEFORE path types to handle anonymous records
        if self.stream.check(&TokenKind::LBrace) {
            return self.parse_record_type();
        }

        // Path-based type (includes generics): List<T>, std::collections::Map
        // Note: SelfValue is `self` (value), SelfType is `Self` (type)
        // Also support super, crate, and module as path roots
        if self.is_ident()
            || self.stream.check(&TokenKind::SelfValue)
            || self.stream.check(&TokenKind::SelfType)
            || self.stream.check(&TokenKind::Super)
            || self.stream.check(&TokenKind::Cog)
            || self.stream.check(&TokenKind::Module)
        {
            return self.parse_path_type(boundary);
        }

        let span = self.stream.current_span();
        Err(ParseError::invalid_syntax("expected type", span))
    }

    fn parse_descriptor_projection(&mut self, start_pos: usize) -> ParseResult<Type> {
        let assoc_span = self.stream.current_span();
        let assoc = Ident::new(self.consume_ident()?, assoc_span);
        self.stream.expect(TokenKind::Lt)?;
        let base = Heap::new(self.parse_type()?);
        self.expect_gt()?;
        Ok(Type::new(
            TypeKind::AssociatedType { base, assoc },
            self.stream.make_span(start_pos),
        ))
    }

    fn parse_meta_carrier_type(
        &mut self,
        start_pos: usize,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        self.stream.advance(); // consume 'meta'
        let inner = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::Meta {
                inner: Heap::new(inner),
            },
            span,
        ))
    }

    /// Parse type lambda: |x| TypeExpr or |x, y| TypeExpr
    /// Used in dependent type contexts: Sigma<A, |a| B(a)>
    /// Grammar: '|' ident {',' ident} '|' type_expr
    fn parse_type_lambda(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();
        self.stream.expect(TokenKind::Pipe)?;

        // Parse parameter names
        let mut params = Vec::new();
        if !self.stream.check(&TokenKind::Pipe) {
            let name_span = self.stream.current_span();
            let name = self.consume_ident()?;
            params.push(Ident::new(name, name_span));

            while self.stream.consume(&TokenKind::Comma).is_some() {
                let name_span = self.stream.current_span();
                let name = self.consume_ident()?;
                params.push(Ident::new(name, name_span));
            }
        }

        self.stream.expect(TokenKind::Pipe)?;

        // Parse body type
        let body = self.parse_type_impl_ctx(false, false, true, false, boundary)?;

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::TypeLambda {
                params: params.into_iter().collect(),
                body: Heap::new(body),
            },
            span,
        ))
    }

    /// Parse meta type: @Expr, @TokenStream, @Type, etc.
    /// Used in staged metaprogramming for compile-time type representations.
    /// Grammar: '@' identifier
    fn parse_meta_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();
        self.stream.expect(TokenKind::At)?;

        // Parse the meta type name
        let name_span = self.stream.current_span();
        let name = self.consume_ident()?;

        let span = self.stream.make_span(start_pos);

        // Construct as a path type with @ prefix
        // The name becomes a path like "@Expr" which the type checker treats as a meta type
        let segment = PathSegment::Name(Ident::new(Text::from(format!("@{}", name)), name_span));
        let path = Path::new(List::from(vec![segment]), span);

        Ok(Type::new(TypeKind::Path(path), span))
    }

    /// Parse anonymous record type: { x: Int, y: Int }
    /// Grammar: record_type = '{' , field_list , '}' ;
    ///
    /// Note: Anonymous record types in type expressions don't support visibility
    /// modifiers or attributes - those are only for named type definitions.
    fn parse_record_type(&mut self) -> ParseResult<Type> {
        use verum_ast::decl::{RecordField, Visibility};

        let start_pos = self.stream.position();
        self.stream.expect(TokenKind::LBrace)?;

        let mut fields = List::new();
        let mut row_var: Maybe<Ident> = Maybe::None;

        // Parse field list: identifier ':' type_expr { ',' identifier ':' type_expr } [ ',' ]
        // followed by an optional row variable: '|' identifier
        while !self.stream.check(&TokenKind::RBrace) {
            // Row variable: `{ fields... | r }` — Row Polymorphism (T1-E)
            if self.stream.consume(&TokenKind::Pipe).is_some() {
                let rv_span = self.stream.current_span();
                let rv_name = self.consume_ident()?;
                row_var = Maybe::Some(Ident::new(rv_name, rv_span));
                break;
            }
            let field_start = self.stream.position();

            // Parse field name
            let name_span = self.stream.current_span();
            let name = self.consume_ident_or_keyword()?;

            // Expect colon
            self.stream.expect(TokenKind::Colon)?;

            // Parse field type
            let ty = self.parse_type()?;

            // Parse optional default value
            let default_value = if self.stream.consume(&TokenKind::Eq).is_some() {
                Maybe::Some(self.parse_expr()?)
            } else {
                Maybe::None
            };

            let field_span = self.stream.make_span(field_start);
            fields.push(RecordField {
                visibility: Visibility::Private,
                name: Ident::new(name, name_span),
                ty,
                attributes: List::new(),
                default_value,
                bit_spec: Maybe::None,
                span: field_span,
            });

            // Consume comma or semicolon as field separator
            // Both are accepted: `{ x: Int, y: Int }` or `{ x: Int; y: Int; }`
            if self.stream.consume(&TokenKind::Comma).is_none()
                && self.stream.consume(&TokenKind::Semicolon).is_none()
            {
                // Not a separator — either `|` (row variable), `}` (end), or error.
                break;
            }
        }

        // Trailing row variable (T1-E): `{ fields... | r }` — possibly after
        // a trailing separator (`{ x: Int, | r }`) or right after the last field.
        if self.stream.consume(&TokenKind::Pipe).is_some() {
            let rv_span = self.stream.current_span();
            let rv_name = self.consume_ident()?;
            row_var = Maybe::Some(Ident::new(rv_name, rv_span));
        }

        self.stream.expect(TokenKind::RBrace)?;

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(TypeKind::Record { fields, row_var }, span))
    }

    /// Parse universe type: `Type`, `Type(0)`, `Type(1)`, `Type(u)`.
    ///
    /// Grammar: universe_type = 'Type' , [ '(' , universe_level , ')' ] ;
    /// universe_level = integer_lit | identifier ;
    ///
    /// Bare `Type` is equivalent to `Type(0)` (the base universe).
    /// `Type(N)` for integer N is a concrete universe level.
    /// `Type(u)` for identifier u is a universe level variable (universe polymorphism).
    fn parse_universe_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Consume 'Type' identifier
        let name = self.consume_ident()?;
        debug_assert_eq!(name.as_str(), "Type");

        // Check for explicit level annotation: Type(...)
        let level = if self.stream.consume(&TokenKind::LParen).is_some() {
            let level_expr = self.parse_universe_level_expr()?;
            self.stream.expect(TokenKind::RParen)?;
            Maybe::Some(level_expr)
        } else {
            // Bare `Type` -- implicitly Type(0)
            Maybe::None
        };

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(TypeKind::Universe { level }, span))
    }

    /// Parse a universe level expression inside `Type(...)`.
    ///
    /// Grammar:
    ///  universe_level_expr = integer_lit
    ///  | identifier
    ///  | 'max' '(' universe_level_expr ',' universe_level_expr ')'
    ///
    /// Examples:
    ///  Type(0) -- concrete level 0
    ///  Type(u) -- level variable u
    ///  Type(max(u, v)) -- maximum of two levels
    fn parse_universe_level_expr(&mut self) -> ParseResult<UniverseLevelExpr> {
        self.enter_recursion()?;
        let result = self.parse_universe_level_expr_inner();
        self.exit_recursion();
        result
    }

    fn parse_universe_level_expr_inner(&mut self) -> ParseResult<UniverseLevelExpr> {
        match self.stream.peek() {
            // Concrete level: 0, 1, 2, ...
            Some(Token {
                kind: TokenKind::Integer(int_lit),
                ..
            }) => {
                let val = int_lit
                    .as_i64()
                    .and_then(|v| u32::try_from(v).ok())
                    .ok_or_else(|| {
                        ParseError::invalid_syntax(
                            "universe level must be a non-negative integer",
                            self.stream.current_span(),
                        )
                    })?;
                self.stream.advance();
                Ok(UniverseLevelExpr::Concrete(val))
            }
            // max(u, v) -- maximum of two universe levels
            Some(Token {
                kind: TokenKind::Ident(kw),
                ..
            }) if kw.as_str() == "max" => {
                self.stream.advance(); // consume 'max'
                self.stream.expect(TokenKind::LParen)?;
                let lhs = self.parse_universe_level_expr()?;
                self.stream.expect(TokenKind::Comma)?;
                let rhs = self.parse_universe_level_expr()?;
                self.stream.expect(TokenKind::RParen)?;
                Ok(UniverseLevelExpr::Max(Heap::new(lhs), Heap::new(rhs)))
            }
            // Level variable: u, v, ...
            Some(Token {
                kind: TokenKind::Ident(_),
                ..
            }) => {
                let var_span = self.stream.current_span();
                let var_name = self.consume_ident()?;
                Ok(UniverseLevelExpr::Variable(Ident::new(var_name, var_span)))
            }
            _ => Err(ParseError::invalid_syntax(
                "expected universe level expression (integer, level variable, or max(u, v))",
                self.stream.current_span(),
            )),
        }
    }

    /// Parse path type expression: `Path<A>(a, b)`.
    /// Grammar: `path_type_expr = 'Path' , type_args , '(' , expression , ',' , expression , ')' ;`
    fn parse_path_type_expr(&mut self, start_pos: usize) -> ParseResult<Type> {
        // Consume 'Path' identifier
        let name = self.consume_ident()?;
        debug_assert_eq!(name.as_str(), "Path");

        // Parse type arguments: <A>
        //

        // Use `expect_gt` to correctly split the outer `>` from a
        // `>>` token produced by the lexer when the carrier itself is
        // generic: `Path<Susp<A>>(…)` tokenises as `Path`, `<`, `Susp`,
        // `<`, `A`, `>>`, `(…)`. Without the shift-split the inner
        // `Susp<A>` consumes the first `>` and the outer close looks
        // like a stray operator. The existing `parse_generic_args`
        // follows this same pattern; aligning with it lets the stdlib
        // use `Path<Type<Indices>>(lhs, rhs)` directly.
        self.stream.expect(TokenKind::Lt)?;
        let carrier = self.parse_type()?;
        self.expect_gt()?;

        // Parse endpoint expressions: (a, b) with optional trailing comma.
        // Trailing commas are a universal convention in Verum (tuples,
        // record literals, argument lists), and the stdlib relies on
        // them for multi-line Path<...>(a, b,) layouts in e.g.
        // `core/math/hott.vr`. Rejecting the trailing comma here would
        // force the stdlib into a one-line style or introduce a pointless
        // stylistic exception.
        // `Path<T>` WITHOUT endpoints is overwhelmingly a user's generic
        // type, not a malformed cubical path: `Path(id): Path<UserId>` is the
        // conventional name for a routing extractor, and a reader who writes
        // it gets `unexpected token in expression: operator `<`` with no
        // mention of cubical paths, endpoints, or that the name is taken.
        // Measured 2026-09-05: `Path<Int>` is refused in every position —
        // return type, parameter, `let` annotation — while `type Path<T> is
        // (T);` PARSES, so the definition looks accepted and every use fails.
        // Say what collided. `Path` is the only capitalised name the grammar
        // claims for a type expression, so this diagnostic covers the whole
        // family. See A70.
        if !self.stream.check(&TokenKind::LParen) {
            return Err(ParseError::invalid_type_syntax(
                "`Path` is reserved for cubical paths, which take two endpoints: `Path<A>(a, b)`",
                self.stream.current_span(),
                "if you meant an ordinary generic type, rename it: `RoutePath<T>`, `FsPath<T>`. The BARE name `Path` is free (that is `core.io.path.Path`); only `Path<…>` is claimed.",
            ));
        }
        self.stream.expect(TokenKind::LParen)?;
        let lhs = self.parse_expr_no_struct()?;
        self.stream.expect(TokenKind::Comma)?;
        let rhs = self.parse_expr_no_struct()?;
        self.stream.consume(&TokenKind::Comma);
        self.stream.expect(TokenKind::RParen)?;

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::PathType {
                carrier: verum_common::Heap::new(carrier),
                lhs: verum_common::Heap::new(lhs),
                rhs: verum_common::Heap::new(rhs),
            },
            span,
        ))
    }

    /// Atomic syntax cannot recurse. Construct it outside the compound-type
    /// dispatcher so leaf temporaries do not accumulate with type nesting.
    fn parse_atomic_type(&mut self) -> Option<Type> {
        let start_pos = self.stream.position();
        let kind = match self.stream.peek_kind()? {
            TokenKind::LParen
                if matches!(self.stream.peek_nth_kind(1), Some(TokenKind::RParen)) =>
            {
                self.stream.advance();
                TypeKind::Unit
            }
            TokenKind::Bang => TypeKind::Never,
            TokenKind::Unknown => TypeKind::Unknown,
            TokenKind::Ident(name) => match name.as_str() {
                "Bool" => TypeKind::Bool,
                "Int" => TypeKind::Int,
                "Float" => TypeKind::Float,
                "Char" => TypeKind::Char,
                "Text" => TypeKind::Text,
                "_" => TypeKind::Inferred,
                _ => return None,
            },
            _ => return None,
        };
        self.stream.advance();
        Some(Type::new(kind, self.stream.make_span(start_pos)))
    }

    /// Parse GenRef type: GenRef<T>
    /// GenRef<T> is a generation-aware reference used in CBGR's lending iterator pattern.
    /// GATs in CBGR use generation tracking instead of lifetime annotations. GenRef wraps
    /// a reference with automatic generation validity checking (~15ns overhead).
    fn parse_genref_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Consume "GenRef"
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.stream.peek()
            && name.as_str() != "GenRef"
        {
            return Err(ParseError::invalid_syntax(
                "expected GenRef",
                self.stream.current_span(),
            ));
        }
        self.stream.advance();

        // Parse <T>
        self.stream.expect(TokenKind::Lt)?;
        let inner = self.parse_type()?;
        self.expect_gt()?;

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::GenRef {
                inner: Box::new(inner),
            },
            span,
        ))
    }

    /// Parse existential type: some T: Bound or some T: Bound1 + Bound2
    /// Existential types represent opaque types implementing certain protocol bounds.
    /// Used for return type abstraction and type erasure: `some T: Bound1 + Bound2`.
    ///
    /// Existential types represent opaque types that implement certain protocols.
    /// They are used for return type abstraction (hiding implementation details)
    /// and for type erasure.
    ///
    /// Examples:
    /// - `some T: Iterator` - some type implementing Iterator
    /// - `some T: Display + Debug` - some type implementing both Display and Debug
    /// - `some I: Iterator where I.Item = Int` - some Iterator yielding Int
    fn parse_existential_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Consume "some"
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.stream.peek()
            && name.as_str() != "some"
        {
            return Err(ParseError::invalid_syntax(
                "expected 'some'",
                self.stream.current_span(),
            ));
        }
        self.stream.advance();

        // Parse the type parameter name: T
        let name_span = self.stream.current_span();
        let name = self.consume_ident()?;
        let name_ident = Ident::new(name, name_span);

        // E098: Check for missing colon - if next is an identifier, it should be preceded by colon
        if !self.stream.check(&TokenKind::Colon) {
            if self.is_ident() || self.stream.check(&TokenKind::LBrace) {
                return Err(ParseError::existential_missing_colon(
                    self.stream.make_span(start_pos),
                ));
            }
        }

        // Expect colon followed by bounds: : Bound1 + Bound2
        self.stream.expect(TokenKind::Colon)?;

        // E097: Check for empty bounds - `some T: {}` or `some T: )`
        if self.stream.check(&TokenKind::LBrace) || self.stream.check(&TokenKind::RParen) {
            return Err(ParseError::existential_no_bounds(
                self.stream.make_span(start_pos),
            ));
        }

        // Parse bounds using parse_type_bounds_or_type to support generic bounds
        // like Iterator<Item = Int>, not just simple paths
        let bounds = self.parse_type_bounds_or_type()?;

        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::Existential {
                name: name_ident,
                bounds,
            },
            span,
        ))
    }

    /// Parse extern function pointer type: extern "C" fn(A, B) -> C
    ///
    /// Syntax:
    /// - `extern fn(...)` - defaults to C calling convention
    /// - `extern "C" fn(...)` - explicit C calling convention
    /// - `extern "stdcall" fn(...)` - Windows stdcall
    /// - `extern "fastcall" fn(...)` - Fast call convention
    /// - `extern "sysv64" fn(...)` - System V AMD64 ABI
    fn parse_extern_function_type(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        self.stream.expect(TokenKind::Extern)?;

        // Parse optional ABI string: "C", "stdcall", "fastcall", "sysv64"
        let calling_convention = if let Some(TokenKind::Text(abi)) = self.stream.peek_kind() {
            let abi_str = abi.clone();
            self.stream.advance(); // consume the string
            match abi_str.as_str() {
                "C" => CallingConvention::C,
                "stdcall" => CallingConvention::StdCall,
                "fastcall" => CallingConvention::FastCall,
                "sysv64" => CallingConvention::SysV64,
                "system" => CallingConvention::System,
                "interrupt" => CallingConvention::Interrupt,
                "naked" => CallingConvention::Naked,
                _ => {
                    return Err(ParseError::invalid_syntax(
                        format!(
                            "unknown calling convention: \"{}\". Expected \"C\", \"stdcall\", \"fastcall\", \"sysv64\", or \"system\"",
                            abi_str
                        ),
                        self.stream.current_span(),
                    ));
                }
            }
        } else {
            // Default to C calling convention if no ABI string
            CallingConvention::C
        };

        // Now parse the function type with the calling convention
        self.parse_function_type(Maybe::Some(calling_convention), boundary)
    }

    fn parse_callable_input_type(&mut self) -> ParseResult<Type> {
        if self.looks_like_sigma_type() {
            self.parse_binding_type(BindingScope::LaterInputs)
        } else {
            self.parse_type()
        }
    }

    /// Parse function type: fn(A, B) -> C or fn<R>(A, R) -> R (rank-2)
    ///
    /// The `calling_convention` parameter is `Some` when parsing extern function
    /// pointer types (e.g., `extern "C" fn(...)`), `None` for regular function types.
    ///
    /// Rank-2 function types have universally quantified type parameters:
    /// - `fn<R>(Reducer<B, R>) -> Reducer<A, R>` - R is quantified within the function type
    /// - This enables storing polymorphic functions as values (e.g., transducers)
    fn parse_function_type(
        &mut self,
        calling_convention: Maybe<CallingConvention>,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        self.stream.expect(TokenKind::Fn)?;

        if !self.stream.check(&TokenKind::Lt) {
            return self.parse_callable_signature(start_pos, calling_convention, boundary, List::new());
        }

        // A rank-2 family scopes over later binders, inputs and the result.
        // Record only membership changes, including shadowing. Roll them back
        // even if the generic list or the remainder of the signature fails.
        let mut changes = List::new();
        let result = match self.parse_generic_params_scoped(Some(&mut changes)) {
            Ok(params) => self.parse_callable_signature(start_pos, calling_convention, boundary, params),
            Err(error) => Err(error),
        };
        for (name, was_family) in changes.into_iter().rev() {
            if was_family {
                self.parameter_families.insert(name);
            } else {
                self.parameter_families.remove(&name);
            }
        }
        result
    }

    fn parse_callable_signature(
        &mut self,
        start_pos: usize,
        calling_convention: Maybe<CallingConvention>,
        boundary: TypeBoundary,
        type_params: List<GenericParam>,
    ) -> ParseResult<Type> {
        // Parameter declarations introduce a name only at the top of this list.
        self.stream.expect(TokenKind::LParen)?;
        let params = if self.stream.check(&TokenKind::RParen) {
            Vec::new()
        } else {
            self.comma_separated(|p| p.parse_callable_input_type())?
        };
        // E061: Unclosed function parameter list
        if self.stream.consume(&TokenKind::RParen).is_none() {
            return Err(ParseError::unclosed_fn_params(
                self.stream.make_span(start_pos),
            ));
        }

        // Optional throws clause: throws(ErrorType) or throws(A | B)
        // throws MUST be followed by parenthesized error type
        if self.stream.check(&TokenKind::Throws) {
            self.stream.advance(); // consume 'throws'
            if self.stream.consume(&TokenKind::LParen).is_some() {
                // Parse error types: Type | Type | ...
                self.parse_type()?;
                while self.stream.consume(&TokenKind::Pipe).is_some() {
                    self.parse_type()?;
                }
                self.stream.expect(TokenKind::RParen)?;
            } else {
                return Err(ParseError::invalid_syntax(
                    "`throws` must be followed by a parenthesized error type, e.g., `throws(Error)`",
                    self.stream.current_span(),
                ));
            }
        }

        // E063: Wrong arrow operator (=> instead of ->)
        if self.stream.check(&TokenKind::FatArrow) {
            return Err(ParseError::with_error_code(
                ParseErrorKind::InvalidSyntax {
                    message: "function type must use `->` not `=>`".into(),
                },
                self.stream.current_span(),
                ErrorCode::WrongArrowOperator,
            ));
        }

        // Parse return type: -> C
        // Use parse_type_with_lookahead to avoid consuming function body { as a refinement
        let return_type = if self.stream.consume(&TokenKind::RArrow).is_some() {
            // E062: Missing return type after arrow
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Semicolon)
                    | Some(TokenKind::RBrace)
                    | Some(TokenKind::RBracket)
                    | None
            ) {
                return Err(ParseError::with_error_code(
                    ParseErrorKind::InvalidSyntax {
                        message: "missing return type after `->`".into(),
                    },
                    self.stream.make_span(start_pos),
                    ErrorCode::FnTypeMissingReturn,
                ));
            }
            self.parse_type_impl_ctx(true, true, true, false, boundary)?
        } else {
            let span = self.stream.current_span();
            Type::unit(span)
        };

        // Optional context clause AFTER return type (CANONICAL FORM)
        // Context clause: `using [Ctx1, Ctx2]` or `using Ctx` after return type (canonical form)
        // Grammar: context_clause = 'using' , context_spec ;
        // Format: fn(A) -> B using [Context] -- bracketed contexts
        // Format: fn(A) -> B using Context -- single context
        // Format: fn(A) using [Context] -- when return type is unit
        // Supports all advanced patterns: negative (!), alias (as), named (:),
        // conditional (if), transforms (.), type arguments (<>)
        let contexts: ContextList = if self.stream.consume(&TokenKind::Using).is_some() {
            self.parse_using_contexts()?.into()
        } else {
            ContextList::empty()
        };

        // Optional where clause for rank-2 types: fn<T>(T) -> T where type T: Clone
        let where_clause = if boundary == TypeBoundary::Ordinary
            && !type_params.is_empty()
            && self.stream.check(&TokenKind::Where)
        {
            Maybe::Some(self.parse_where_clause()?)
        } else {
            Maybe::None
        };

        let span = self.stream.make_span(start_pos);

        // Create Rank2Function if we have type parameters, otherwise regular Function
        let kind = if type_params.is_empty() {
            TypeKind::Function {
                is_async: false,
                params: params.into_iter().collect::<List<_>>(),
                return_type: Box::new(return_type),
                calling_convention,
                contexts,
            }
        } else {
            TypeKind::Rank2Function {
                is_async: false,
                type_params,
                params: params.into_iter().collect::<List<_>>(),
                return_type: Box::new(return_type),
                calling_convention,
                contexts,
                where_clause,
            }
        };

        Ok(Type::new(kind, span))
    }

    /// Parse an async callable, preserving its declared eager output.
    fn parse_async_function_type(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();
        self.stream.expect(TokenKind::Async)?;
        let mut ty = self.parse_function_type(Maybe::None, boundary)?;
        match &mut ty.kind {
            TypeKind::Function { is_async, .. }
            | TypeKind::Rank2Function { is_async, .. } => *is_async = true,
            _ => return Err(ParseError::invalid_syntax(
                "internal error: expected function type",
                self.stream.make_span(start_pos),
            )),
        }
        ty.span = self.stream.make_span(start_pos);
        Ok(ty)
    }

    /// A comma at this parenthesis depth constructs a tuple, including (T,).
    fn parse_tuple_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        self.stream.expect(TokenKind::LParen)?;

        let mut has_comma = false;
        let mut types = if self.stream.check(&TokenKind::RParen) {
            Vec::new()
        } else {
            self.comma_separated(|parser| {
                let ty = if parser.looks_like_sigma_type() {
                    let scope = if has_comma { BindingScope::LaterInputs } else { BindingScope::FirstParenthesized };
                    parser.parse_binding_type(scope)?
                } else {
                    parser.parse_type()?
                };
                has_comma |= parser.stream.check(&TokenKind::Comma);
                Ok(ty)
            })?
        };

        self.stream.expect(TokenKind::RParen)?;
        let span = self.stream.make_span(start_pos);
        if !has_comma && let Some(inner) = types.pop() {
            return Ok(inner);
        }

        Ok(Type::new(
            TypeKind::Tuple(types.into_iter().collect::<List<_>>()),
            span,
        ))
    }

    /// Parse array or slice type: [T; N] or [T]
    fn parse_array_or_slice_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        self.stream.expect(TokenKind::LBracket)?;

        // E074: Array missing element type - [; 10] or []
        if self.stream.check(&TokenKind::Semicolon) || self.stream.check(&TokenKind::RBracket) {
            return Err(ParseError::array_missing_element(
                self.stream.make_span(start_pos),
            ));
        }

        let element = self.parse_type()?;

        // E073: Missing semicolon before size - [T N] instead of [T; N]
        // If we see an integer directly after the type (no semicolon), that's an error
        if matches!(self.stream.peek_kind(), Some(TokenKind::Integer(_))) {
            return Err(ParseError::array_double_semicolon(
                self.stream.make_span(start_pos),
            ));
        }

        let result = if self.stream.consume(&TokenKind::Semicolon).is_some() {
            // E073: Array double semicolon - [T;; N]
            if self.stream.check(&TokenKind::Semicolon) {
                return Err(ParseError::array_double_semicolon(
                    self.stream.make_span(start_pos),
                ));
            }
            // E071: Array missing size - [T;] no size after semicolon
            if self.stream.check(&TokenKind::RBracket) {
                return Err(ParseError::array_missing_size(
                    self.stream.make_span(start_pos),
                ));
            }
            // Array type: [T; N]
            let size = self.parse_expr()?;
            // E070: Unclosed array type - [T; N) missing ]
            if self.stream.consume(&TokenKind::RBracket).is_none() {
                return Err(ParseError::unclosed_array_type(
                    self.stream.make_span(start_pos),
                ));
            }

            let span = self.stream.make_span(start_pos);
            Type::new(
                TypeKind::Array {
                    element: Box::new(element),
                    size: Some(Box::new(size)),
                },
                span,
            )
        } else {
            // Slice type: [T]
            // E070: Unclosed array/slice type
            if self.stream.consume(&TokenKind::RBracket).is_none() {
                return Err(ParseError::unclosed_array_type(
                    self.stream.make_span(start_pos),
                ));
            }

            let span = self.stream.make_span(start_pos);
            Type::new(TypeKind::Slice(Box::new(element)), span)
        };

        Ok(result)
    }

    /// Parse reference types: &T, &mut T, &checked T, &unsafe T, &'a T, %T, *const T, *mut T
    /// Also handles && (AmpersandAmpersand) by splitting it into two & tokens for double references: &&T
    fn parse_reference_type(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Handle && (AmpersandAmpersand) token by splitting it into two & tokens
        // This allows us to parse &&T as &(&T)
        // Track whether we came from a pending split (for E056 check below)
        let from_pending_split = self.pending_ampersand;
        let has_ampersand = if self.pending_ampersand {
            // Consume the pending & from a previous && split
            self.pending_ampersand = false;
            // We already "consumed" one & from the &&, now we need to actually advance past the && token
            // But only if we haven't already advanced past it
            if self.stream.peek_kind() == Some(&TokenKind::AmpersandAmpersand) {
                self.stream.advance();
            }
            true
        } else if self.stream.consume(&TokenKind::Ampersand).is_some() {
            true
        } else if self.stream.peek_kind() == Some(&TokenKind::AmpersandAmpersand) {
            // Split && into two & tokens
            // First & is "consumed" now, second & will be consumed when pending_ampersand is processed
            self.pending_ampersand = true;
            // Don't advance! Keep the && token in the stream for now
            true
        } else {
            false
        };

        // CBGR references: &T, &mut T, &checked T, &unsafe T, &'a T
        if has_ampersand {
            // E056: Double ampersand with space `& &T`
            // Skip this check if we came from a pending split (e.g., parsing &&&T)
            // because in that case the following & is expected for the third reference level
            if !from_pending_split && self.stream.check(&TokenKind::Ampersand) {
                return Err(ParseError::double_ampersand_ref(
                    self.stream.make_span(start_pos),
                ));
            }

            // E057: Reference without type `&)` or `&;` or `&,`
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::RParen)
                    | Some(TokenKind::Semicolon)
                    | Some(TokenKind::Comma)
                    | Some(TokenKind::RBracket)
            ) {
                return Err(ParseError::ref_without_type(
                    self.stream.make_span(start_pos),
                ));
            }

            // Optional lifetime annotation: &'a T
            // Note: Currently the AST doesn't store lifetime in Reference types,
            // but we parse it for forward compatibility
            let _lifetime = if matches!(self.stream.peek_kind(), Some(TokenKind::Lifetime(_))) {
                Some(self.parse_lifetime()?)
            } else {
                None
            };

            // Check for &checked or &unsafe
            let is_checked = self.stream.consume(&TokenKind::Checked).is_some();
            let is_unsafe = if !is_checked {
                self.stream.consume(&TokenKind::Unsafe).is_some()
            } else {
                false
            };

            // E058: Double checked `&checked checked T` or double unsafe
            if is_checked && self.stream.check(&TokenKind::Checked) {
                return Err(ParseError::double_checked_ref(
                    self.stream.make_span(start_pos),
                ));
            }
            if is_unsafe && self.stream.check(&TokenKind::Unsafe) {
                return Err(ParseError::double_checked_ref(
                    self.stream.make_span(start_pos),
                ));
            }

            // E059: Conflicting modifiers `&checked unsafe T`
            if is_checked && self.stream.check(&TokenKind::Unsafe) {
                return Err(ParseError::conflicting_ref_modifiers(
                    self.stream.make_span(start_pos),
                ));
            }
            if is_unsafe && self.stream.check(&TokenKind::Checked) {
                return Err(ParseError::conflicting_ref_modifiers(
                    self.stream.make_span(start_pos),
                ));
            }

            // Check for mut
            let mutable = self.stream.consume(&TokenKind::Mut).is_some();

            // E058: Double mut `&mut mut T`
            if mutable && self.stream.check(&TokenKind::Mut) {
                return Err(ParseError::double_checked_ref(
                    self.stream.make_span(start_pos),
                ));
            }

            // Parse inner type WITHOUT refinements
            // Refinements on references are parsed at the outer level, not inside the reference.
            // This prevents the parser from consuming function body braces as refinements:
            // where F: fn(Int) -> Int { body }
            // Without this, the parser would try to parse `Int{ body }` as a refinement.
            // If you need &(Int{> 0}), write it explicitly with parentheses.
            let inner = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
            let span = self.stream.make_span(start_pos);

            let kind = if is_checked {
                TypeKind::CheckedReference {
                    mutable,
                    inner: Box::new(inner),
                }
            } else if is_unsafe {
                TypeKind::UnsafeReference {
                    mutable,
                    inner: Box::new(inner),
                }
            } else {
                TypeKind::Reference {
                    mutable,
                    inner: Box::new(inner),
                }
            };

            return Ok(Type::new(kind, span));
        }

        // Ownership reference: %T, %mut T
        if self.stream.consume(&TokenKind::Percent).is_some() {
            let mutable = self.stream.consume(&TokenKind::Mut).is_some();
            // Parse inner type WITHOUT refinements to avoid consuming function body brace
            let inner = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
            let span = self.stream.make_span(start_pos);

            return Ok(Type::new(
                TypeKind::Ownership {
                    mutable,
                    inner: Box::new(inner),
                },
                span,
            ));
        }

        // Raw pointer: *const T, *mut T, or bare *T (defaults to *mut for C FFI)
        // Also handle ** for double pointers by splitting StarStar token
        let has_star = if self.pending_star {
            // Consume the pending * from a previous StarStar split
            self.pending_star = false;
            if self.stream.peek_kind() == Some(&TokenKind::StarStar) {
                self.stream.advance();
            }
            true
        } else if self.stream.consume(&TokenKind::Star).is_some() {
            true
        } else if self.stream.peek_kind() == Some(&TokenKind::StarStar) {
            // Split ** into two * tokens
            self.pending_star = true;
            // Don't advance! Keep the ** token in the stream
            true
        } else {
            false
        };

        if has_star {
            // Check for volatile pointer: *volatile T or *volatile mut T
            if self.stream.consume(&TokenKind::Volatile).is_some() {
                let mutable = self.stream.consume(&TokenKind::Mut).is_some();
                let inner = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
                let span = self.stream.make_span(start_pos);
                return Ok(Type::new(
                    TypeKind::VolatilePointer {
                        mutable,
                        inner: Box::new(inner),
                    },
                    span,
                ));
            }

            let mutable = if self.stream.consume(&TokenKind::Mut).is_some() {
                true
            } else if self.stream.consume(&TokenKind::Const).is_some() {
                false
            } else {
                // Allow bare pointer syntax for C FFI: *void, *FILE
                // Defaults to mutable (*mut) for C compatibility
                true
            };

            // Parse inner type WITHOUT refinements to avoid consuming function body brace
            // For example: fn get_ptr() -> *const Int { body }
            // Without this, the parser would try to parse `Int{ body }` as a refinement.
            let inner = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
            let span = self.stream.make_span(start_pos);

            return Ok(Type::new(
                TypeKind::Pointer {
                    mutable,
                    inner: Box::new(inner),
                },
                span,
            ));
        }

        Err(ParseError::invalid_syntax(
            "expected reference type",
            self.stream.current_span(),
        ))
    }

    /// Parse path-based type with optional generic arguments.
    /// Also handles associated type instantiation: Protocol::Assoc<T> or Self.Item<T>
    fn parse_path_type(&mut self, boundary: TypeBoundary) -> ParseResult<Type> {
        let start_pos = self.stream.position();
        let value_self = self.stream.check(&TokenKind::SelfValue);
        let mut base_type = self.parse_path_type_head(start_pos, boundary)?;
        if value_self && self.stream.check(&TokenKind::LParen)
            && let TypeKind::Qualified { self_ty, assoc_name, trait_ref } = &base_type.kind
            && trait_ref.segments.is_empty()
            && matches!(&self_ty.kind, TypeKind::Path(p) if p.segments.as_slice() == [PathSegment::SelfValue])
        {
            // A method on the value `self` and a member of the type `Self`
            // have different receivers. Keep the former as a value path.
            let segments = List::from_iter([PathSegment::SelfValue, PathSegment::Name(assoc_name.clone())]);
            base_type.kind = TypeKind::Path(Path::new(segments, base_type.span));
        }
        // E055: Detect double opening angle bracket like List<<Int>
        // The lexer tokenizes << as LtLt (left shift), so we need to check for it
        if self.stream.check(&TokenKind::LtLt) {
            return Err(ParseError::double_angle_bracket(self.stream.current_span()));
        }

        if self.stream.check(&TokenKind::Lt) {
            let args = self.parse_generic_args()?;
            self.finish_generic_path_type(base_type, args, start_pos)
        } else {
            self.parse_parenthesized_type_arguments(base_type, start_pos, boundary)
        }
    }

    fn parse_parenthesized_type_arguments(
        &mut self,
        base_type: Type,
        start_pos: usize,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        if !self.stream.check(&TokenKind::LParen) {
            return Ok(base_type);
        }
        // A method application can start its argument list with any value
        // expression, including a static call such as C.target(f).
        let method = match &base_type.kind {
            TypeKind::Qualified { assoc_name, .. } => Some(assoc_name.as_str()),
            TypeKind::Path(path) if path.segments.len() > 1 => Some(path.last_segment_name()),
            _ => None,
        };
        let bound_family = matches!(&base_type.kind, TypeKind::Path(path)
            if path.as_ident().is_some_and(|name| self.parameter_families.contains(&name.name)));
        if bound_family
            || method.is_some_and(|name| name.chars().next().is_some_and(char::is_lowercase))
            || matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::Integer(_)) | Some(TokenKind::Float(_))
                | Some(TokenKind::Text(_)) | Some(TokenKind::True)
                | Some(TokenKind::False) | Some(TokenKind::Minus)
                | Some(TokenKind::SelfValue)
            )
            // Value-dependent type application: `B(x)`, `B(a1)`,
            // where the first argument is a lowercase identifier
            // referring to a value in scope (dependent type binder).
            // Types follow the Verum uppercase-convention, so a
            // lowercase Ident in argument position is unambiguously
            // a value, not a type — this pattern is pervasive in
            // HoTT signatures like `fn(x: A) -> B(x)`.
            || matches!(
                self.stream.peek_nth_kind(1),
                Some(TokenKind::Ident(name))
                    if name.as_str().chars().next().is_some_and(|c| c.is_lowercase())
            )
        {
            self.parse_dependent_type_arguments(base_type, start_pos)
        } else {
            self.parse_constructor_type_arguments(base_type, start_pos, boundary)
        }
    }

    fn finish_generic_path_type(
        &mut self,
        base_type: Type,
        args: Vec<GenericArg>,
        start_pos: usize,
    ) -> ParseResult<Type> {
        let generic_ty = Type::new(
            TypeKind::Generic {
                base: Box::new(base_type),
                args: args.into_iter().collect(),
            },
            self.stream.make_span(start_pos),
        );
        if self.stream.check(&TokenKind::LParen) {
            self.parse_dependent_type_arguments(generic_ty, start_pos)
        } else {
            Ok(generic_ty)
        }
    }

    /// Resolve the syntactic path/projection head before recursing into arguments.
    fn parse_path_type_head(
        &mut self,
        start_pos: usize,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        let path = match boundary {
            TypeBoundary::Ordinary => self.parse_path()?,
            TypeBoundary::Quantifier => {
                let segment = self.parse_path_segment()?;
                Path::new(List::from_iter([segment]), self.stream.make_span(start_pos))
            }
        };

        // Check for associated type projection with dot notation: Self.Item<T>, T.Item<U>
        // This is Verum's syntax for associated types (not Self::Item)
        // Associated type projection with dot notation: `Self.Item<T>`, `T.Assoc<U>`
        // GATs allow associated types to have their own type parameters (future release feature)

        // A multi-segment dotted path in type position is grammar rule
        // `path_type = path` (grammar/verum.ebnf:1274 -> :515): a qualified
        // *name*. Whether an interior segment denotes a module or an
        // associated-type projection is a NAME-RESOLUTION question, not a
        // parse-tree-shape one -- the resolver's `resolve_qualified_type`
        // already resolves module-qualified `Path`s, `Self.Item`
        // projections, and `super`/`crate` prefixes. The only signal
        // available at parse time is the Verum case convention that both
        // this parser (dependent value-arg detection, below) and the type
        // resolver (path_resolution.rs uppercase-last-segment fallbacks)
        // already rely on: module segments and the navigation heads
        // `super`/`crate`/`.` are module-like; type names and
        // associated-type names are uppercase (or `Self`).
        //
        // Split `mod0.mod1. ... Type.Assoc0. ...` at the FIRST type-like
        // segment: everything up to and including the type name is ONE
        // module-qualified `Path`; each following segment is a genuine
        // associated-type projection wrapped in `Qualified`.
        //
        //   * `T.Item`, `Self.Item`, `C.Iter.Item` -- the first type-like
        //     segment is index 0, so this reproduces the historical parse
        //     byte-for-byte (base `Path([head])`, remainder projected).
        //   * `core.net.http2.hpack.HpackError` -- the leading lowercase
        //     modules stay path segments instead of being mis-nested
        //     inside-out as `HpackError<hpack<http2<net<core>>>>` (T0269).
        let mut base_type = if path.segments.len() > 1 {
            let segments_vec: Vec<_> = path.segments.iter().cloned().collect();

            // First "type-like" segment: `Self`, or an uppercase-initial
            // name. Navigation heads (`super`/`crate`/relative `.`) and
            // lowercase names are module prefixes.
            let type_idx = segments_vec.iter().position(|seg| match seg {
                PathSegment::SelfValue => true,
                PathSegment::Name(ident) => ident
                    .name
                    .as_str()
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_uppercase()),
                _ => false,
            });

            match type_idx {
                // No type-like segment (all-lowercase / navigation-only):
                // the whole path is a single module-qualified name. Keep it
                // as one `Path`; resolution uses its final segment.
                None => Type::new(
                    TypeKind::Path(path.clone()),
                    self.stream.make_span(start_pos),
                ),
                Some(idx) => {
                    // Base path = module prefix + the type name itself.
                    let base_path = Path::new(
                        segments_vec[..=idx].iter().cloned().collect::<List<_>>(),
                        path.span,
                    );
                    let mut current_type = Type::new(TypeKind::Path(base_path), path.span);

                    // Segments after the type name are associated-type
                    // projections: `Type.Assoc0.Assoc1 ...`.
                    for segment in segments_vec.iter().skip(idx + 1) {
                        // Convert segment to an Ident for the associated type name
                        let assoc_ident = match segment {
                            PathSegment::Name(ident) => ident.clone(),
                            PathSegment::SelfValue => Ident::new("Self", path.span),
                            PathSegment::Super => Ident::new("super", path.span),
                            PathSegment::Cog => Ident::new("crate", path.span),
                            _ => {
                                return Err(ParseError::invalid_syntax(
                                    "expected identifier for associated type name",
                                    path.span,
                                ));
                            }
                        };

                        // Wrap current type in a Qualified type
                        current_type = Type::new(
                            TypeKind::Qualified {
                                self_ty: Box::new(current_type),
                                trait_ref: Path::new(List::new(), path.span),
                                assoc_name: assoc_ident,
                            },
                            path.span,
                        );
                    }

                    current_type
                }
            }
        } else {
            // Single segment path - just a regular path type
            Type::new(
                TypeKind::Path(path.clone()),
                self.stream.make_span(start_pos),
            )
        };

        // Handle additional dot notation for nested associated types: Self.Item.Output
        // This is less common but still valid
        //

        // IMPORTANT: Only consume `.` if followed by an identifier.
        // This prevents `.` from being consumed when it's used as a separator in
        // forall/exists expressions (e.g., `forall i: T . body`), where the `.`
        // separates the quantifier binding from the body expression.
        while boundary == TypeBoundary::Ordinary
            && self.stream.check(&TokenKind::Dot)
            && self.is_dot_followed_by_ident()
        {
            self.stream.advance(); // consume '.'
            // Parse the associated type name
            let assoc_span = self.stream.current_span();
            let assoc_name = self.consume_ident()?;
            let assoc_ident = Ident::new(assoc_name, assoc_span);

            // Create a Qualified type: Self.Item
            // Note: For Self.Item, the trait_ref is empty (we'll use the path itself)
            // This will be resolved during type checking
            base_type = Type::new(
                TypeKind::Qualified {
                    self_ty: Box::new(base_type),
                    trait_ref: Path::new(List::new(), assoc_span),
                    assoc_name: assoc_ident,
                },
                self.stream.make_span(start_pos),
            );
        }

        Ok(base_type)
    }

    /// The value-argument grammar is shared by bare and generic carriers.
    fn parse_dependent_type_arguments(
        &mut self,
        base_type: Type,
        start_pos: usize,
    ) -> ParseResult<Type> {
        self.stream.advance(); // consume `(`
        let mut value_args: Vec<Expr> = Vec::new();
        if !self.stream.check(&TokenKind::RParen) {
            loop {
                if !self.tick() || self.is_aborted() {
                    break;
                }
                let expr = self.parse_expr_no_struct()?;
                value_args.push(expr);
                if self.stream.consume(&TokenKind::Comma).is_none() {
                    break;
                }
                if self.stream.check(&TokenKind::RParen) {
                    break;
                }
            }
        }
        self.stream.expect(TokenKind::RParen)?;
        let span = self.stream.make_span(start_pos);
        Ok(Type::new(
            TypeKind::DependentApp {
                carrier: Box::new(base_type),
                value_args: value_args.into_iter().collect::<List<_>>(),
            },
            span,
        ))
    }

    fn parse_constructor_type_arguments(
        &mut self,
        base_type: Type,
        start_pos: usize,
        boundary: TypeBoundary,
    ) -> ParseResult<Type> {
        self.stream.advance(); // consume (

        let args = if self.stream.check(&TokenKind::RParen) {
            Vec::new()
        } else {
            self.comma_separated(|p| {
                // Use parse_type_no_refinement to avoid consuming { } as refinement
                // This is crucial for function type bounds in where clauses:
                // where F: fn(Int) -> Int { body }
                // We don't want to consume the function body { } as a type refinement
                let ty = p.parse_type_no_refinement()?;
                Ok(GenericArg::Type(ty))
            })?
        };

        self.stream.expect(TokenKind::RParen)?;

        // Check for function trait return type syntax: -> R
        // This converts Fn(T, U) -> R into Fn<(T, U), Output = R>
        let mut final_args = args;
        if self.stream.consume(&TokenKind::RArrow).is_some() {
            // Use parse_type_no_refinement to avoid consuming { } as refinement
            // This is especially important in where clauses
            let return_type = self.parse_type_impl_ctx(false, false, true, false, boundary)?;
            // Add Output = R as an associated type binding
            // For now, we'll represent this as a Const generic arg wrapping the type
            // The type checker will interpret this correctly
            final_args.push(GenericArg::Type(return_type));
        }

        let span = self.stream.make_span(start_pos);

        Ok(Type::new(
            TypeKind::Generic {
                base: Box::new(base_type),
                args: final_args.into_iter().collect::<List<_>>(),
            },
            span,
        ))
    }

    /// Parse generic arguments: <T, U, const N: usize, _>
    /// Supports Higher-Kinded Types (HKT) with _ placeholder
    pub(crate) fn parse_generic_args(&mut self) -> ParseResult<Vec<GenericArg>> {
        let start_pos = self.begin_generic_args()?;
        let args = self.comma_separated(Self::parse_generic_argument)?;

        // E051: Unclosed constraint generic (missing >)
        if self.expect_gt().is_err() {
            return Err(ParseError::unclosed_constraint_generic(
                self.stream.make_span(start_pos),
            ));
        }

        Ok(args)
    }

    fn begin_generic_args(&mut self) -> ParseResult<usize> {
        let start_pos = self.stream.position();

        // E055: Detect double opening angle bracket like List<<Int>
        // The lexer tokenizes << as LtLt (left shift), so we need to check for it
        if self.stream.check(&TokenKind::LtLt) {
            return Err(ParseError::double_angle_bracket(self.stream.current_span()));
        }

        self.stream.expect(TokenKind::Lt)?;

        // E055: Also detect when we have <$ followed by another <
        if self.stream.check(&TokenKind::Lt) {
            return Err(ParseError::double_angle_bracket(self.stream.current_span()));
        }

        // Grammar requires at least one type argument (verum.ebnf line 537):
        // type_args = '<' , type_arg , { ',' , type_arg } , '>' ;
        // Empty generics like Vec<> are NOT valid according to the grammar.
        // E052: Empty generic type arguments
        if self.stream.check(&TokenKind::Gt) || self.pending_gt {
            return Err(ParseError::empty_generic_args(
                self.stream.make_span(start_pos),
            ));
        }
        Ok(start_pos)
    }

    fn parse_generic_argument(&mut self) -> ParseResult<GenericArg> {
        // Check for HKT placeholder: _
        // This represents a type constructor hole in higher-kinded types
        // Example: Functor<F<_>> where F is a type constructor
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.stream.peek()
            && name.as_str() == "_"
        {
            let span = self.stream.current_span();
            self.stream.advance();
            // Create an inferred type to represent the HKT placeholder
            return Ok(GenericArg::Type(Type::inferred(span)));
        }

        // Check for lifetime argument: 'a, 'b, 'static
        // Lifetimes in type arguments: Type<'a, T>
        if matches!(self.stream.peek_kind(), Some(TokenKind::Lifetime(_))) {
            let lifetime = self.parse_lifetime()?;
            return Ok(GenericArg::Lifetime(lifetime));
        }

        // Check if this is definitely a const expression (integer/float literal,
        // or array literal for const generic shapes like [3, 4])
        // Integer, float literals, and array literals should NEVER be parsed as types
        let is_definitely_const = matches!(
            self.stream.peek_kind(),
            Some(TokenKind::Integer(_)) | Some(TokenKind::Float(_)) | Some(TokenKind::LBracket)
        );

        if is_definitely_const {
            self.parse_generic_const_argument()
        } else {
            self.parse_generic_type_argument()
        }
    }

    fn parse_generic_const_argument(&mut self) -> ParseResult<GenericArg> {
        // Parse as full const expression (handles 0 + n, 2 * k, etc.)
        // Stop before generic delimiters and shift operators.
        let const_start = self.stream.position();
        let mut expr = self.parse_expr_bp(GENERIC_ARG_MIN_BP)?;
        // Comparison heuristic: if `>` follows and has an RHS before another `>`,
        // treat as comparison (e.g., Proof<3 > 0>)
        if matches!(
            self.stream.peek_kind(),
            Some(TokenKind::Gt) | Some(TokenKind::GtEq) | Some(TokenKind::LtEq)
        ) {
            let cmp_cp = self.stream.position();
            let cmp_tok = self.stream.peek_kind().cloned();
            self.stream.advance();
            let has_rhs = matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Integer(_))
                    | Some(TokenKind::Float(_))
                    | Some(TokenKind::Ident(_))
                    | Some(TokenKind::LParen)
                    | Some(TokenKind::True)
                    | Some(TokenKind::False)
                    | Some(TokenKind::Minus)
                    | Some(TokenKind::Bang)
            );
            if has_rhs {
                let rhs = self.parse_expr_bp(GENERIC_ARG_MIN_BP)?;
                if matches!(
                    self.stream.peek_kind(),
                    Some(TokenKind::Gt) | Some(TokenKind::GtGt)
                ) || self.pending_gt
                {
                    let op = match cmp_tok {
                        Some(TokenKind::Gt) => verum_ast::BinOp::Gt,
                        Some(TokenKind::GtEq) => verum_ast::BinOp::Ge,
                        Some(TokenKind::LtEq) => verum_ast::BinOp::Le,
                        _ => verum_ast::BinOp::Gt,
                    };
                    let span = self.stream.make_span(const_start);
                    expr = verum_ast::Expr::new(
                        verum_ast::ExprKind::Binary {
                            op,
                            left: Heap::new(expr),
                            right: Heap::new(rhs),
                        },
                        span,
                    );
                } else {
                    self.stream.reset_to(cmp_cp);
                }
            } else {
                self.stream.reset_to(cmp_cp);
            }
        }
        Ok(GenericArg::Const(expr.into()))
    }

    fn parse_generic_type_argument(&mut self) -> ParseResult<GenericArg> {
        // Check for associated type binding: Target=Type
        // Peek ahead to see if we have Ident = Type pattern
        let checkpoint = self.stream.position();
        if let Some(Token {
            kind: TokenKind::Ident(name),
            span,
        }) = self.stream.peek()
        {
            let ident_span = *span;
            let ident_name = name.clone();
            self.stream.advance(); // consume identifier

            if self.stream.check(&TokenKind::Eq) {
                self.stream.advance(); // consume '='
                return self.parse_generic_binding(ident_name, ident_span, checkpoint);
            }

            // Not a binding, restore position and continue
            self.stream.reset_to(checkpoint);
        }

        // The recursive type parse must not retain expression-construction locals.
        let checkpoint_before_type = self.stream.position();
        if let Some(ty) = self.optional(|parser| parser.parse_type()) {
            self.finish_generic_type_argument(ty, checkpoint_before_type)
        } else {
            self.parse_generic_expression_argument()
        }
    }

    fn parse_generic_binding(
        &mut self,
        name: Text,
        name_span: verum_ast::Span,
        start_pos: usize,
    ) -> ParseResult<GenericArg> {
        let ty = self.parse_type_no_refinement()?;
        let span = self.stream.make_span(start_pos);
        Ok(GenericArg::Binding(TypeBinding::new(
            Ident::new(name, name_span),
            ty,
            span,
        )))
    }

    /// Resolve value-expression suffixes only after nested type parsing returns.
    fn finish_generic_type_argument(
        &mut self,
        ty: Type,
        checkpoint_before_type: usize,
    ) -> ParseResult<GenericArg> {
        // Check if the next token is an arithmetic operator
        // If so, this should be a const expression, not a type
        let is_arithmetic_continuation = matches!(
            self.stream.peek_kind(),
            Some(TokenKind::Plus)
                | Some(TokenKind::Minus)
                | Some(TokenKind::Star)
                | Some(TokenKind::Slash)
                | Some(TokenKind::Percent)
                | Some(TokenKind::EqEq)
                | Some(TokenKind::BangEq)
        );
        if is_arithmetic_continuation {
            self.stream.reset_to(checkpoint_before_type);
            self.parse_generic_const_argument()
        } else {
            // Check if `>` after a type is actually a comparison operator
            // E.g.: Proof<n > 0> -- `n` parsed as type, `>` is comparison
            //

            // EXCLUSION: `(` as the first token of the RHS is ambiguous
            // with a DependentApp value-argument list `Outer<Type<…>(…)>`.
            // In the stdlib HoTT pattern `Foo<Bar<A>(v)>` the `(v)` is a
            // DependentApp suffix of Bar<A>, not a comparison rhs; eagerly
            // interpreting it as `Bar > (v)` would eat the outer `>` and
            // strand Foo's `<…>` unclosed. Users who *do* want a comparison
            // with a parenthesized rhs can wrap the whole predicate in
            // an explicit refinement (`T{ n > (expr) }`).
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Gt) | Some(TokenKind::GtEq) | Some(TokenKind::LtEq)
            ) {
                let cmp_cp = self.stream.position();
                let cmp_tok = self.stream.peek_kind().cloned();
                self.stream.advance();
                let has_rhs = matches!(
                    self.stream.peek_kind(),
                    Some(TokenKind::Integer(_))
                        | Some(TokenKind::Float(_))
                        | Some(TokenKind::Ident(_))
                        | Some(TokenKind::True)
                        | Some(TokenKind::False)
                        | Some(TokenKind::Minus)
                        | Some(TokenKind::Bang)
                );
                if has_rhs {
                    let rhs = self.parse_expr_bp(GENERIC_ARG_MIN_BP)?;
                    if matches!(
                        self.stream.peek_kind(),
                        Some(TokenKind::Gt) | Some(TokenKind::GtGt)
                    ) || self.pending_gt
                    {
                        // Convert type to expression and build comparison
                        let lhs = match &ty.kind {
                            TypeKind::Path(path) => verum_ast::Expr::new(
                                verum_ast::ExprKind::Path(path.clone()),
                                ty.span,
                            ),
                            _ => verum_ast::Expr::new(
                                verum_ast::ExprKind::Path(verum_ast::Path::new(
                                    List::from(vec![verum_ast::ty::PathSegment::Name(Ident::new(
                                        Text::from("_"),
                                        ty.span,
                                    ))]),
                                    ty.span,
                                )),
                                ty.span,
                            ),
                        };
                        let op = match cmp_tok {
                            Some(TokenKind::Gt) => verum_ast::BinOp::Gt,
                            Some(TokenKind::GtEq) => verum_ast::BinOp::Ge,
                            Some(TokenKind::LtEq) => verum_ast::BinOp::Le,
                            _ => verum_ast::BinOp::Gt,
                        };
                        let span = self.stream.make_span(checkpoint_before_type);
                        return Ok(GenericArg::Const(
                            verum_ast::Expr::new(
                                verum_ast::ExprKind::Binary {
                                    op,
                                    left: Heap::new(lhs),
                                    right: Heap::new(rhs),
                                },
                                span,
                            )
                            .into(),
                        ));
                    }
                }
                self.stream.reset_to(cmp_cp);
            }
            Ok(GenericArg::Type(ty))
        }
    }

    fn parse_generic_expression_argument(&mut self) -> ParseResult<GenericArg> {
        // Check if this looks like a const expression (ident, paren, etc.)
        // to avoid hanging on invalid tokens
        let can_be_const = self.stream.peek().is_some_and(|token| token.is_literal())
            || matches!(
                self.stream.peek_kind(),
                Some(TokenKind::Ident(_))
                | Some(TokenKind::LParen)
                | Some(TokenKind::LBracket)     // Array literal: [3, 4]
                | Some(TokenKind::Minus)
                | Some(TokenKind::Bang)
                | Some(TokenKind::SelfValue)
                | Some(TokenKind::Proof)
                | Some(TokenKind::Exists)
                | Some(TokenKind::Forall)
                | Some(TokenKind::Pipe)         // Closure: |n| expr
                | Some(TokenKind::PipePipe)     // Closure: || expr
                | Some(TokenKind::Fn | TokenKind::Pure) // Function type: fn(...) -> T
            );

        // Quantifiers, parenthesized expressions and value expressions share
        // the same delimiter-aware binding power.
        if can_be_const {
            let expr = self.parse_expr_bp(GENERIC_ARG_MIN_BP)?;
            Ok(GenericArg::Const(expr.into()))
        } else {
            Err(ParseError::invalid_syntax(
                "expected type or const expression in generic argument",
                self.stream.current_span(),
            ))
        }
    }

    /// Parse a const expression in generic argument position.
    /// This is similar to parse_expr() but stops at generic argument boundaries (comma and >).
    ///
    /// Examples:
    /// - `10` - simple integer literal
    /// - `N + 1` - const expression with identifier
    /// - `SIZE * 2` - const expression with binary operator
    pub(crate) fn parse_refinement_predicate(&mut self) -> ParseResult<RefinementPredicate> {
        let start_pos = self.stream.position();

        // Rule 1: Inline refinement {expr} or {expr1, expr2, ...}
        // Grammar: refinement_predicates = refinement_predicate , { ',' , refinement_predicate } ;
        if self.stream.consume(&TokenKind::LBrace).is_some() {
            // Track brace depth to disambiguate > in nested refinement types like Option<Int{> 0}>
            self.brace_depth += 1;

            // GRAMMAR: refinement_predicates = refinement_predicate , { ',' , refinement_predicate } ;
            // At least one predicate is REQUIRED.
            if self.stream.check(&TokenKind::RBrace) {
                return Err(ParseError::empty_construct(
                    "refinement type",
                    "at least one predicate is required",
                    self.stream.current_span(),
                ));
            }

            // E053: Colon without name `{ : len > 0 }`
            if self.stream.check(&TokenKind::Colon) {
                return Err(ParseError::invalid_refinement_syntax(
                    "unexpected ':' at start of refinement; expected expression",
                    self.stream.current_span(),
                ));
            }

            // A comma conjoins complete predicates. Named predicates retain
            // their existing descriptive label syntax.
            let parse_clause = |parser: &mut Self| -> ParseResult<Expr> {
                if matches!(parser.stream.peek_kind(), Some(TokenKind::Ident(_)))
                    && parser.stream.peek_nth_kind(1) == Some(&TokenKind::Colon)
                {
                    parser.stream.advance();
                    parser.stream.advance();
                }
                parser.parse_refinement_expr()
            };
            let mut predicate = parse_clause(self)?;
            while self.stream.consume(&TokenKind::Comma).is_some() {
                if self.stream.check(&TokenKind::RBrace) {
                    return Err(ParseError::invalid_refinement_syntax(
                        "trailing comma in refinement without predicate",
                        self.stream.current_span(),
                    ));
                }
                let next = parse_clause(self)?;
                let span = predicate.span.merge(next.span);
                predicate = Expr::new(
                    verum_ast::ExprKind::Binary {
                        op: verum_ast::BinOp::And,
                        left: Heap::new(predicate),
                        right: Heap::new(next),
                    },
                    span,
                );
            }

            self.stream.expect(TokenKind::RBrace)?;
            self.brace_depth -= 1;
            return Ok(RefinementPredicate::new(predicate, self.stream.make_span(start_pos)));
        }

        // Rule 2: Lambda-style: where |x| expr
        // Rule 5: Bare where (deprecated): where expr
        if self.stream.consume(&TokenKind::Where).is_some() {
            // Check for lambda: |x|
            // Note: PipePipe (||) is NOT a valid lambda start - empty parameters are
            // meaningless in refinement types since we need a binding variable.
            if self.stream.check(&TokenKind::PipePipe) {
                // Error: || looks like a lambda but has no parameter
                // In refinement types, we need a binding like |x| to refer to the value
                return Err(ParseError::invalid_syntax(
                    "empty lambda parameter in refinement type: expected `|x|` with a binding parameter, not `||`",
                    self.stream.current_span(),
                ));
            }

            if self.stream.check(&TokenKind::Pipe) {
                self.stream.expect(TokenKind::Pipe)?;
                // Allow keywords like `result` as lambda parameter names
                let name_span = self.stream.current_span();
                let name = self.consume_ident_or_keyword()?;
                self.stream.expect(TokenKind::Pipe)?;

                let expr = self.parse_expr()?;
                let span = self.stream.make_span(start_pos);

                return Ok(RefinementPredicate::with_binding(
                    expr,
                    Maybe::Some(Ident::new(name, name_span)),
                    span,
                ));
            } else {
                // Skip optional 'value' keyword in refinement predicates
                // This allows `where value self >= 0.0` as equivalent to `where self >= 0.0`
                if let Some(Token {
                    kind: TokenKind::Ident(name),
                    ..
                }) = self.stream.peek()
                {
                    if name.as_str() == "value" {
                        self.stream.advance(); // consume 'value'
                    }
                }

                // Bare where expression (Rule 5 - implicit 'it' binding)
                // Parse the expression, then validate no trailing tokens remain
                //

                let first_expr = self.parse_refinement_expr()?;

                // Check for comma-separated predicates: `where self >= 0, self < N`
                // This is common in type definitions like:
                // type ValidIndex<const N: Int> is Int where self >= 0, self < N;
                //

                // IMPORTANT: Only consume commas if the next tokens look like a predicate
                // expression (comparison, identifier followed by comparison, etc.), NOT
                // if they look like a parameter declaration (identifier followed by colon).
                // This prevents `Type where pred, param: Type` from consuming the parameter.
                let mut exprs = vec![first_expr];
                while self.stream.check(&TokenKind::Comma) {
                    // Look ahead: if comma is followed by `ident :` it's a parameter, not another predicate
                    let is_param = matches!(
                        (self.stream.peek_nth_kind(1), self.stream.peek_nth_kind(2)),
                        (Some(&TokenKind::Ident(_)), Some(&TokenKind::Colon))
                    );
                    if is_param {
                        break;
                    }
                    self.stream.advance(); // consume comma
                    // Parse next predicate expression
                    let next_expr = self.parse_refinement_expr()?;
                    exprs.push(next_expr);
                }

                // Combine all predicates with && if there are multiple
                let expr = if exprs.len() == 1 {
                    // SAFETY: len() == 1 guarantees exactly one element
                    exprs
                        .into_iter()
                        .next()
                        .expect("exprs.len() == 1 guarantees one element")
                } else {
                    use verum_ast::{BinOp, Expr, ExprKind};
                    // SAFETY: else branch means len() > 1, so reduce returns Some
                    exprs
                        .into_iter()
                        .reduce(|acc, expr| {
                            let combined_span = acc.span.merge(expr.span);
                            Expr::new(
                                ExprKind::Binary {
                                    op: BinOp::And,
                                    left: Box::new(acc),
                                    right: Box::new(expr),
                                },
                                combined_span,
                            )
                        })
                        .expect("exprs.len() > 1 guarantees reduce returns Some")
                };

                // Validate: after parsing all predicate expressions, we should be at
                // a valid terminator. If there are unexpected tokens (like "x x > 0"
                // where only first "x" is consumed), this is a malformed refinement.
                //

                // Valid terminators for a bare where refinement:
                // - End of input (for parse_type_str)
                // - Semicolon (for type definitions: `type Pos is Int where x > 0;`)
                // - RBrace (for inline refinement end)
                // - RParen (for tuple/function types)
                // - RBracket (for array types)
                // - RAngle (for generics: `List<Int where x > 0>`)
                // - Where (for chained where clauses)
                // - LBrace (for following function/impl body - but NOT directly after bare where)
                //

                // Invalid: Identifier, number, or operator immediately following
                // (indicates malformed syntax like "x x > 0")
                // Note: Comma is no longer valid here since we consumed all comma-separated predicates
                let is_valid_terminator = match self.stream.peek_kind() {
                    None => true,                 // End of input (past last token)
                    Some(TokenKind::Eof) => true, // Explicit EOF token
                    Some(TokenKind::Semicolon) => true,
                    Some(TokenKind::RBrace) => true,
                    Some(TokenKind::RParen) => true,
                    Some(TokenKind::RBracket) => true,
                    Some(TokenKind::Gt) => true, // Closing angle bracket for generics
                    Some(TokenKind::Where) => true,
                    Some(TokenKind::LBrace) => true, // Function body following
                    Some(TokenKind::Pipe) => true,   // Pattern alternative
                    _ => false,
                };

                if !is_valid_terminator {
                    return Err(ParseError::invalid_syntax(
                        "unexpected token after refinement predicate: check for malformed lambda syntax (use `|x| expr` not `x expr`)",
                        self.stream.current_span(),
                    ));
                }

                let span = self.stream.make_span(start_pos);
                return Ok(RefinementPredicate::new(expr, span));
            }
        }

        Err(ParseError::invalid_syntax(
            "expected refinement predicate",
            self.stream.current_span(),
        ))
    }

    /// Parse a path: foo.bar.baz or just foo
    pub fn parse_path(&mut self) -> ParseResult<Path> {
        let start_pos = self.stream.position();

        let mut segments = Vec::new();

        // Parse first segment.  Path-leading keywords (`self`, `super`,
        // `cog`) only carry their special "navigation" semantics when
        // they appear at position 0 — `super.foo` reaches into the
        // parent module, `cog.foo` resets to the cog root, etc.
        segments.push(self.parse_path_segment()?);

        // Parse remaining segments: .foo.bar
        // Note: We use . (Dot) for paths in PRIMARY context (e.g., Color.Red)
        // In POSTFIX context, . is still used for field/method access on expressions
        //

        // IMPORTANT: Only consume `.` if followed by an identifier-like token.
        // This prevents `.` from being consumed when it's used as a separator in
        // forall/exists expressions (e.g., `forall i: T . body`), where the `.`
        // separates the quantifier binding from the body expression.
        //
        // Continuation segments are pure module-name identifiers — the
        // navigation keywords `cog` / `super` / `self` are NOT valid
        // here (you cannot navigate to "the cog root in the middle of
        // an absolute path", and `mount core.cog.manifest.X` would
        // otherwise have its `cog` keyword silently reset the whole
        // path to ["manifest"] via `extract_path`'s `Cog =>
        // parts.clear()` arm, breaking every `core.cog.<sub>.<item>`
        // mount).  Use `consume_ident_or_any_keyword` so the literal
        // keyword spellings are accepted as identifier names instead.
        while self.stream.check(&TokenKind::Dot) && self.is_dot_followed_by_ident() {
            self.stream.advance(); // consume '.'
            segments.push(self.parse_path_continuation_segment()?);
        }

        let span = self.stream.make_span(start_pos);
        Ok(Path::new(segments.into_iter().collect::<List<_>>(), span))
    }

    /// Parse a non-leading path segment.
    ///
    /// The grammar makes every segment the same production —
    /// `path_segment = identifier | 'self' | 'super' | 'crate'` — so `super`
    /// navigates in a continuation exactly as it does leading. A module can
    /// never be *named* `super`, so the spelling is unambiguous: `super.super.x`
    /// must parse as `[Super, Super, Name(x)]`, not `[Super, Name("super"),
    /// Name(x)]` — otherwise every consumer that pops `PathSegment::Super`
    /// (extract_path, re-export collectors) mis-resolves the parent depth by
    /// one (T0397).
    ///
    /// `cog`/`crate` and `self` deliberately stay literal names here: crate-root
    /// navigation is only meaningful leading, and `mount core.cog.manifest.X`
    /// relies on a mid-path `cog` remaining a name — otherwise extract_path's
    /// `Cog => parts.clear()` collapses the whole path. A mid-path `self` is a
    /// no-op only a real module directory of that name would carry.
    pub(crate) fn parse_path_continuation_segment(&mut self) -> ParseResult<PathSegment> {
        if self.stream.consume(&TokenKind::Super).is_some() {
            return Ok(PathSegment::Super);
        }
        let span = self.stream.current_span();
        let name = self.consume_ident_or_any_keyword()?;
        Ok(PathSegment::Name(Ident::new(name, span)))
    }

    /// Parse a path segment
    pub(crate) fn parse_path_segment(&mut self) -> ParseResult<PathSegment> {
        // Handle both `self` (SelfValue token) and `Self` (SelfType token)
        if self.stream.consume(&TokenKind::SelfValue).is_some()
            || self.stream.consume(&TokenKind::SelfType).is_some()
        {
            return Ok(PathSegment::SelfValue);
        }

        // Handle super keyword
        if self.stream.consume(&TokenKind::Super).is_some() {
            return Ok(PathSegment::Super);
        }

        // Handle crate keyword
        if self.stream.consume(&TokenKind::Cog).is_some() {
            return Ok(PathSegment::Cog);
        }

        // Use consume_ident_or_any_keyword to allow keywords (like 'async') as module names
        let span = self.stream.current_span();
        let name = self.consume_ident_or_any_keyword()?;
        Ok(PathSegment::Name(Ident::new(name, span)))
    }

    /// Parse a single lifetime: 'a, 'static, etc.
    fn parse_lifetime(&mut self) -> ParseResult<Lifetime> {
        if let Some(Token {
            kind: TokenKind::Lifetime(name),
            span,
        }) = self.stream.peek()
        {
            let name = name.clone();
            let span = *span;
            self.stream.advance();
            Ok(Lifetime { name, span })
        } else {
            Err(ParseError::invalid_syntax(
                "expected lifetime (e.g., 'a, 'b, 'static)",
                self.stream.current_span(),
            ))
        }
    }

    /// Parse generic parameters: <T, U, const N: usize>
    pub fn parse_generic_params(&mut self) -> ParseResult<List<GenericParam>> {
        self.parse_generic_params_scoped(None)
    }

    fn parse_generic_params_scoped(
        &mut self,
        mut changes: Maybe<&mut List<(Text, bool)>>,
    ) -> ParseResult<List<GenericParam>> {
        let start_pos = self.stream.position();
        self.stream.expect(TokenKind::Lt)?;

        let params = if self.stream.check(&TokenKind::Gt) || self.pending_gt {
            // E042: Empty generic parameter list <> is not allowed
            let span = self.stream.current_span();
            self.expect_gt()?;
            return Err(ParseError::invalid_syntax(
                "empty generic parameter list '<>' is not allowed; provide at least one type parameter",
                span,
            ));
        } else {
            self.comma_separated(|p| {
                let param = p.parse_generic_param()?;
                if let Some(changes) = changes.as_deref_mut() {
                    p.bind_callable_parameter(&param.kind, changes);
                }
                Ok(param)
            })?
        };

        // E041: Missing generic closing bracket
        self.expect_gt()
            .map_err(|_| ParseError::missing_generic_close(self.stream.current_span()))?;

        // E069: Check for duplicate generic parameter names
        {
            let mut seen = std::collections::HashSet::new();
            for param in &params {
                let name_str = match &param.kind {
                    GenericParamKind::Type { name, .. } => Some(name.as_str()),
                    GenericParamKind::HigherKinded { name, .. } => Some(name.as_str()),
                    GenericParamKind::KindAnnotated { name, .. } => Some(name.as_str()),
                    GenericParamKind::Const { name, .. } => Some(name.as_str()),
                    GenericParamKind::Meta { name, .. } => Some(name.as_str()),
                    GenericParamKind::Context { name, .. } => Some(name.as_str()),
                    GenericParamKind::Lifetime { name } => Some(name.name.as_str()),
                    GenericParamKind::Level { name, .. } => Some(name.name.as_str()),
                };
                if let Some(n) = name_str {
                    // Skip duplicate check for `_` — anonymous/placeholder type params
                    // are allowed to appear multiple times (e.g., `type F<_, _>` in HKT)
                    if n != "_" && !seen.insert(n.to_string()) {
                        return Err(ParseError::duplicate_generic_param(n, param.span));
                    }
                }
            }
        }

        Ok(params.into_iter().collect::<List<_>>())
    }

    fn bind_callable_parameter(&mut self, kind: &GenericParamKind, changes: &mut List<(Text, bool)>) {
        let (name, is_family) = match kind {
            GenericParamKind::Meta { name, ty, .. } => (name, Self::is_parameter_family(ty)),
            GenericParamKind::Type { name, .. }
            | GenericParamKind::HigherKinded { name, .. }
            | GenericParamKind::KindAnnotated { name, .. }
            | GenericParamKind::Const { name, .. } => (name, false),
            GenericParamKind::Lifetime { .. }
            | GenericParamKind::Context { .. }
            | GenericParamKind::Level { .. } => return,
        };
        let was_family = self.parameter_families.contains(&name.name);
        if is_family != was_family {
            changes.push((name.name.clone(), was_family));
            if is_family {
                self.parameter_families.insert(name.name.clone());
            } else {
                self.parameter_families.remove(&name.name);
            }
        }
    }

    /// Parse a single generic parameter
    ///
    /// Supports both explicit and implicit parameters:
    /// - Explicit: `T`, `T: Display`, `N: meta Nat`
    /// - Implicit: `{T}`, `{A: Type}`, `{n: meta Nat}`
    ///
    /// Implicit params use braces: `{T}`, `{A: Type}`, `{n: meta Nat}` — inferred from usage.
    /// Explicit params are bare: `T`, `T: Display`, `N: meta Nat`.
    /// Dependent type params use `meta` keyword to indicate compile-time-only values.
    fn parse_generic_param(&mut self) -> ParseResult<GenericParam> {
        let start_pos = self.stream.position();

        // Check for implicit parameter: {T}, {T: Type}, {n: meta Nat}
        // Implicit parameters are inferred from usage context
        let is_implicit = self.stream.consume(&TokenKind::LBrace).is_some();

        // Check for lifetime parameter: 'a, 'static
        if matches!(self.stream.peek_kind(), Some(TokenKind::Lifetime(_))) {
            let lifetime = self.parse_lifetime()?;
            if is_implicit {
                self.stream.expect(TokenKind::RBrace)?;
            }
            let span = self.stream.make_span(start_pos);
            return Ok(GenericParam {
                kind: GenericParamKind::Lifetime { name: lifetime },
                is_implicit,
                span,
            });
        }

        // Check for context parameter: using C
        // Context polymorphism: generic params can be context-typed for abstracting over context sets
        // Enables higher-order functions to propagate contexts from callbacks
        // Example: fn map<T, U, using C>(iter: I, f: fn(T) -> U using C) -> MapIter using C
        if self.stream.consume(&TokenKind::Using).is_some() {
            let name_span = self.stream.current_span();
            let name = self.consume_ident()?;
            if is_implicit {
                self.stream.expect(TokenKind::RBrace)?;
            }
            let span = self.stream.make_span(start_pos);
            return Ok(GenericParam {
                kind: GenericParamKind::Context {
                    name: Ident::new(name, name_span),
                },
                is_implicit,
                span,
            });
        }

        // Check for universe level parameter: universe u
        // Universe polymorphism -- preferred form per grammar/verum.ebnf.
        // Grammar: universe_param = 'universe' , identifier ;
        // Example: @universe_poly fn id<universe u, A: Type(u)>(x: A) -> A { x }
        // Note: 'universe' is context-sensitive -- only acts as a keyword inside generic params.
        if let Some(Token {
            kind: TokenKind::Ident(kw),
            ..
        }) = self.stream.peek()
            && kw.as_str() == "universe"
        {
            // Consume the contextual 'universe' keyword
            self.stream.advance();
            let name_span = self.stream.current_span();
            let name = self.consume_ident()?;
            if is_implicit {
                self.stream.expect(TokenKind::RBrace)?;
            }
            let span = self.stream.make_span(start_pos);
            return Ok(GenericParam {
                kind: GenericParamKind::Level {
                    name: Ident::new(name, name_span),
                },
                is_implicit,
                span,
            });
        }

        // Check for placeholder type parameter: _
        // This is used for HKT: type F<_>
        if let Some(Token {
            kind: TokenKind::Ident(name),
            ..
        }) = self.stream.peek()
            && name.as_str() == "_"
        {
            let span = self.stream.current_span();
            self.stream.advance();
            if is_implicit {
                self.stream.expect(TokenKind::RBrace)?;
            }
            return Ok(GenericParam {
                kind: GenericParamKind::Type {
                    name: Ident::new(Text::from("_"), span),
                    bounds: List::new(),
                    default: Maybe::None,
                },
                is_implicit,
                span: self.stream.make_span(start_pos),
            });
        }

        // Try: N: meta Type or N: meta Type{refinement}
        // Also handles HKT syntax: F<_> where F is a type constructor
        if self.is_ident() {
            let checkpoint = self.stream.position();
            let name_span = self.stream.current_span();
            let name = self.consume_ident()?;

            // Check for HKT syntax: F<_> or F<_, _>
            // This declares a type parameter that is itself a type constructor
            if self.stream.check(&TokenKind::Lt) {
                // Parse the generic args to get the HKT structure
                // Example: F<_> -> name="F", args=[Inferred]
                let args = self.parse_generic_args()?;

                // Validate that all arguments are placeholders (_)
                // HKT parameters must use _ to indicate type constructor arity
                // T<U> is invalid - should be T<_> for HKT or just T for a regular type parameter
                for arg in args.iter() {
                    if let GenericArg::Type(ty) = arg {
                        // Check if this is an inferred type (placeholder _)
                        if !matches!(ty.kind, TypeKind::Inferred) {
                            return Err(ParseError::invalid_syntax(
                                "invalid generic parameter syntax: type parameters cannot have non-placeholder generic arguments. Use _ for higher-kinded types (e.g., F<_>)",
                                ty.span,
                            ));
                        }
                    }
                }

                // The name with its type constructor arity is represented
                // by storing just the name - the type checker will infer
                // that this is a type constructor based on usage
                // For now, we just record the name and continue
                // The presence of generic args indicates this is an HKT parameter

                // Check for bounds after the HKT declaration
                let bounds = if self.stream.consume(&TokenKind::Colon).is_some() {
                    // E089: Leading plus after colon
                    if self.stream.check(&TokenKind::Plus) {
                        return Err(ParseError::leading_pipe_no_context(
                            self.stream.current_span(),
                        ));
                    }
                    // E090: Check for missing constraint after colon
                    if matches!(
                        self.stream.peek_kind(),
                        Some(TokenKind::Gt)
                            | Some(TokenKind::Comma)
                            | Some(TokenKind::RBrace)
                            | None
                    ) {
                        return Err(ParseError::missing_constraint(
                            self.stream.make_span(start_pos),
                        ));
                    }
                    if self.stream.check(&TokenKind::Bang)
                        || self.is_ident()
                        || matches!(self.stream.peek_kind(), Some(TokenKind::Fn | TokenKind::Async | TokenKind::Pure))
                    {
                        self.parse_type_bounds_or_type()?
                    } else {
                        List::new()
                    }
                } else {
                    List::new()
                };

                // CRITICAL FIX: Return HigherKinded, not Type!
                // F<_> should create a HigherKinded param with arity 1
                // F<_, _> should create a HigherKinded param with arity 2
                // Higher-kinded types: `F<_>` creates a HigherKinded param with arity 1
                let arity = args.len();
                if is_implicit {
                    self.stream.expect(TokenKind::RBrace)?;
                }
                let span = self.stream.make_span(start_pos);
                return Ok(GenericParam {
                    kind: GenericParamKind::HigherKinded {
                        name: Ident::new(name, name_span),
                        arity,
                        bounds,
                    },
                    is_implicit,
                    span,
                });
            }

            // E092: Check for double colon before consuming
            if self.stream.check(&TokenKind::ColonColon) {
                return Err(ParseError::double_colon_constraint(
                    self.stream.current_span(),
                ));
            }

            if self.stream.consume(&TokenKind::Colon).is_some() {
                // E092: Check for double colon after first colon
                if self.stream.check(&TokenKind::Colon) {
                    return Err(ParseError::double_colon_constraint(
                        self.stream.current_span(),
                    ));
                }

                // E089: Leading plus after colon (like `T: + Clone`)
                if self.stream.check(&TokenKind::Plus) {
                    return Err(ParseError::leading_pipe_no_context(
                        self.stream.current_span(),
                    ));
                }

                // E090: Check for missing constraint after colon
                if matches!(
                    self.stream.peek_kind(),
                    Some(TokenKind::Gt) | Some(TokenKind::Comma) | Some(TokenKind::RBrace) | None
                ) {
                    return Err(ParseError::missing_constraint(
                        self.stream.make_span(start_pos),
                    ));
                }

                // Check for universe level parameter: u: Level
                // Grammar: level_param = identifier , ':' , 'Level' ;
                // Enables universe polymorphism in type/function declarations.
                if let Some(Token {
                    kind: TokenKind::Ident(bound_name),
                    ..
                }) = self.stream.peek()
                {
                    if bound_name.as_str() == "Level" {
                        // Consume 'Level'
                        self.stream.advance();
                        if is_implicit {
                            self.stream.expect(TokenKind::RBrace)?;
                        }
                        let span = self.stream.make_span(start_pos);
                        return Ok(GenericParam {
                            kind: GenericParamKind::Level {
                                name: Ident::new(name, name_span),
                            },
                            is_implicit,
                            span,
                        });
                    }
                }

                // Check for kind annotation: F: Type -> Type
                // Grammar: kind_annotated_param = identifier ':' kind_expr
                //  kind_expr = 'Type' [ '->' kind_expr ] | '(' kind_expr ')'
                // Disambiguates from protocol bounds (T: Display) by the presence of
                // an arrow-kind expression. Bare Type and Type(u) retain their
                // universe-bound interpretation.
                if self.starts_arrow_kind() {
                    let kind_ann = self.parse_kind_annotation()?;

                    // Optional additional protocol bounds after '+': F: Type -> Type + Functor
                    let bounds = if self.stream.consume(&TokenKind::Plus).is_some() {
                        self.parse_type_bounds_or_type()?
                    } else {
                        List::new()
                    };

                    if is_implicit {
                        self.stream.expect(TokenKind::RBrace)?;
                    }
                    let span = self.stream.make_span(start_pos);
                    return Ok(GenericParam {
                        kind: GenericParamKind::KindAnnotated {
                            name: Ident::new(name, name_span),
                            kind: kind_ann,
                            bounds,
                        },
                        is_implicit,
                        span,
                    });
                }

                // Check for meta parameter
                if self.stream.consume(&TokenKind::Meta).is_some() {
                    let ty = self.parse_type()?;

                    // Optional inline refinement: {> 0}
                    // Note: for implicit params, the outer braces are already consumed
                    // so we need to check for inner refinement braces separately
                    let refinement = if !is_implicit && self.stream.check(&TokenKind::LBrace) {
                        self.stream.expect(TokenKind::LBrace)?;
                        let expr = self.parse_expr()?;
                        self.stream.expect(TokenKind::RBrace)?;
                        Some(Box::new(expr))
                    } else {
                        None
                    };

                    if is_implicit {
                        self.stream.expect(TokenKind::RBrace)?;
                    }
                    let span = self.stream.make_span(start_pos);
                    return Ok(GenericParam {
                        kind: GenericParamKind::Meta {
                            name: Ident::new(name, name_span),
                            ty,
                            refinement,
                        },
                        is_implicit,
                        span,
                    });
                }

                // Type parameter with bounds: T: Display or T: Display + Debug
                // Also supports function type bounds: F: Fn(T) -> U
                let bounds = if self.stream.check(&TokenKind::Bang)
                    || self.is_ident()
                    || matches!(self.stream.peek_kind(), Some(TokenKind::Fn | TokenKind::Async | TokenKind::Pure))
                {
                    self.parse_type_bounds_or_type()?
                } else {
                    List::new()
                };

                // Optional default: T = Default
                let default = if self.stream.consume(&TokenKind::Eq).is_some() {
                    Some(self.parse_type()?)
                } else {
                    None
                };

                if is_implicit {
                    self.stream.expect(TokenKind::RBrace)?;
                }
                let span = self.stream.make_span(start_pos);
                return Ok(GenericParam {
                    kind: GenericParamKind::Type {
                        name: Ident::new(name, name_span),
                        bounds,
                        default,
                    },
                    is_implicit,
                    span,
                });
            } else {
                // A type parameter without bounds: `T`, or `T = Default`.
                //
                // THE DEFAULT BELONGS TO THE PARAMETER, NOT TO THE BOUNDS.
                // Only the bounded branch above looked for `=`, so
                // `<B: Named = Text>` parsed and `<B = Text>` did not —
                // the unbounded spelling, which is the common one, hit
                // "unclosed delimiter '<'" at the `=`. Same shape as the
                // qualified/bare pattern pair in `bind_pattern`: two
                // spellings of one thing, and the guard written on only
                // one of them.
                let default = if self.stream.consume(&TokenKind::Eq).is_some() {
                    Some(self.parse_type()?)
                } else {
                    None
                };
                if is_implicit {
                    self.stream.expect(TokenKind::RBrace)?;
                }
                let span = self.stream.make_span(start_pos);
                return Ok(GenericParam {
                    kind: GenericParamKind::Type {
                        name: Ident::new(name, name_span),
                        bounds: List::new(),
                        default,
                    },
                    is_implicit,
                    span,
                });
            }
        }

        // const N: Type (deprecated - use meta instead)
        if self.stream.consume(&TokenKind::Const).is_some() {
            let name_span = self.stream.current_span();
            let name = self.consume_ident()?;

            self.stream.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;

            if is_implicit {
                self.stream.expect(TokenKind::RBrace)?;
            }
            let span = self.stream.make_span(start_pos);
            return Ok(GenericParam {
                kind: GenericParamKind::Const {
                    name: Ident::new(name, name_span),
                    ty,
                },
                is_implicit,
                span,
            });
        }

        // If we started with { but didn't find a valid param, that's an error
        if is_implicit {
            return Err(ParseError::invalid_syntax(
                "expected identifier after '{' for implicit generic parameter",
                self.stream.current_span(),
            ));
        }

        Err(ParseError::invalid_syntax(
            "expected generic parameter",
            self.stream.current_span(),
        ))
    }

    /// Parse type bounds: Protocol1 + Protocol2 + !Protocol3
    pub fn parse_type_bounds(&mut self) -> ParseResult<List<TypeBound>> {
        let start_pos = self.stream.position();
        let mut bounds = Vec::new();

        // E089: Leading plus is not valid
        if self.stream.check(&TokenKind::Plus) {
            return Err(ParseError::leading_pipe_no_context(
                self.stream.current_span(),
            ));
        }

        loop {
            // Safety: prevent infinite loop
            if !self.tick() || self.is_aborted() {
                break;
            }

            let bound_start = self.stream.position();
            let pos_before = self.stream.position();

            // Negative bound: !Protocol
            if self.stream.consume(&TokenKind::Bang).is_some() {
                // E093: Check for double negation
                if self.stream.check(&TokenKind::Bang) {
                    return Err(ParseError::double_negation_bound(
                        self.stream.current_span(),
                    ));
                }
                // E090: Missing bound after `!`
                if !self.is_ident() {
                    return Err(ParseError::missing_constraint(
                        self.stream.make_span(bound_start),
                    ));
                }
                let path = self.parse_path()?;
                let span = self.stream.make_span(bound_start);

                bounds.push(TypeBound {
                    kind: TypeBoundKind::NegativeProtocol(path),
                    span,
                });
            } else {
                // Positive bound: Protocol or Protocol<T>
                // Use parse_type_no_refinement to correctly handle generic arguments
                let bound_type = self.parse_type_no_refinement()?;
                let bound = self.type_to_type_bound(bound_type)?;
                bounds.push(bound);
            }

            // Safety: Ensure we made forward progress
            if self.stream.position() == pos_before {
                return Err(ParseError::invalid_syntax(
                    "parser made no progress in type bounds",
                    self.stream.current_span(),
                ));
            }

            // Check for more bounds: + Protocol
            if self.stream.consume(&TokenKind::Plus).is_none() {
                break;
            }

            // GRAMMAR: bounds = bound , { '+' , bound } ;
            // After consuming '+', another bound is expected.
            // Allow trailing '+' (common pattern) - just break the loop
            let is_lifetime = matches!(self.stream.peek_kind(), Some(TokenKind::Lifetime(_)));
            if !self.stream.check(&TokenKind::Bang)
                && !self.is_ident()
                && !self.stream.check(&TokenKind::SelfType)
                && !matches!(self.stream.peek_kind(), Some(TokenKind::Fn | TokenKind::Async | TokenKind::Pure))
                && !is_lifetime
            {
                // Trailing '+' is invalid per grammar: bounds = bound , { '+' , bound } ;
                return Err(ParseError::invalid_syntax(
                    "trailing `+` in type bounds is not allowed; expected another bound after `+`",
                    self.stream.current_span(),
                ));
            }
            // Handle lifetime bounds: consume and skip (lifetimes are informational in Verum)
            if is_lifetime {
                self.stream.advance(); // consume the lifetime token
                continue;
            }
        }

        if bounds.is_empty() {
            return Err(ParseError::invalid_syntax(
                "expected at least one type bound",
                self.stream.current_span(),
            ));
        }

        Ok(bounds.into_iter().collect::<List<_>>())
    }

    /// Parse type bounds or a single type (for function type bounds like `F: Fn(T) -> U`).
    /// This method handles:
    /// - Protocol bounds: `T: Clone + Debug`
    /// - Function type bounds: `F: Fn(T) -> U`
    /// - Negative bounds: `T: !Send`
    /// - Other complex type bounds
    ///
    /// If the bound is a simple path (protocol name), it creates a Protocol bound.
    /// Function signatures create a callable capability, distinct from equality.
    pub fn parse_type_bounds_or_type(&mut self) -> ParseResult<List<TypeBound>> {
        let start_pos = self.stream.position();

        // E089: Leading plus is not valid
        if self.stream.check(&TokenKind::Plus) {
            return Err(ParseError::leading_pipe_no_context(
                self.stream.current_span(),
            ));
        }

        // Check for negative bound: !Protocol
        // This must come before parse_type_no_refinement because ! can be a unary operator in types
        let mut bounds = if self.stream.consume(&TokenKind::Bang).is_some() {
            // E093: Check for double negation
            if self.stream.check(&TokenKind::Bang) {
                return Err(ParseError::double_negation_bound(
                    self.stream.current_span(),
                ));
            }
            // E090: Missing bound after `!`
            if !self.is_ident() {
                return Err(ParseError::missing_constraint(
                    self.stream.make_span(start_pos),
                ));
            }
            let path = self.parse_path()?;
            let span = self.stream.make_span(start_pos);
            vec![TypeBound {
                kind: TypeBoundKind::NegativeProtocol(path),
                span,
            }]
        } else {
            // Try to parse as a type first
            // This handles both simple paths (Protocol) and complex types (fn(T) -> U)
            // NOTE: Use parse_type_no_refinement to avoid consuming { as a refinement in impl blocks
            let first_type = self.parse_type_no_refinement()?;
            vec![self.type_to_type_bound(first_type)?]
        };

        // Check if this is followed by a + (multiple protocol bounds)
        if self.stream.check(&TokenKind::Plus) {
            // Multiple protocol bounds
            while self.stream.consume(&TokenKind::Plus).is_some() {
                let bound_start = self.stream.position();

                // Negative bound: !Protocol
                if self.stream.consume(&TokenKind::Bang).is_some() {
                    // E093: Check for double negation
                    if self.stream.check(&TokenKind::Bang) {
                        return Err(ParseError::double_negation_bound(
                            self.stream.current_span(),
                        ));
                    }
                    // E090: Missing bound after `!`
                    if !self.is_ident() {
                        return Err(ParseError::missing_constraint(
                            self.stream.make_span(bound_start),
                        ));
                    }
                    let path = self.parse_path()?;
                    let span = self.stream.make_span(bound_start);
                    bounds.push(TypeBound {
                        kind: TypeBoundKind::NegativeProtocol(path),
                        span,
                    });
                } else if matches!(self.stream.peek_kind(), Some(TokenKind::Lifetime(_))) {
                    // Lifetime bound: 'static, 'a, etc. - consume and skip (informational in Verum)
                    self.stream.advance();
                } else if self.is_ident() || self.stream.check(&TokenKind::SelfType)
                    || matches!(self.stream.peek_kind(), Some(TokenKind::Fn | TokenKind::Async | TokenKind::Pure)) {
                    // Positive bound: Protocol or Protocol<T>
                    // Use parse_type_no_refinement to correctly handle generic arguments
                    let bound_type = self.parse_type_no_refinement()?;
                    let bound = self.type_to_type_bound(bound_type)?;
                    bounds.push(bound);
                } else {
                    // GRAMMAR: bounds = bound , { '+' , bound } ;
                    // After '+', another bound is required. Trailing '+' is invalid.
                    return Err(ParseError::invalid_syntax(
                        "trailing `+` in type bounds is not allowed; expected another bound after `+`",
                        self.stream.current_span(),
                    ));
                }
            }
        }

        Ok(bounds.into_iter().collect::<List<_>>())
    }

    /// Convert a Type to a TypeBound.
    /// - If it's a simple path, creates a Protocol bound
    /// - If it's a generic type (like Iterator<Item = T>), creates a GenericProtocol bound
    /// - Function signatures create callable bounds, independently of exact equations.
    /// - Other existing type-formation constraints keep their structural carrier.
    fn type_to_type_bound(&self, ty: Type) -> ParseResult<TypeBound> {
        let span = ty.span;

        match &ty.kind {
            // If it's a simple path, convert to Protocol bound
            TypeKind::Path(path) => Ok(TypeBound {
                kind: TypeBoundKind::Protocol(path.clone()),
                span,
            }),
            // If it's a generic type (like Iterator<Item = Self.Item>), use GenericProtocol
            TypeKind::Generic { base, .. } => {
                // Only use GenericProtocol if the base is a path (protocol name)
                if matches!(&base.kind, TypeKind::Path(_)) {
                    Ok(TypeBound {
                        kind: TypeBoundKind::GenericProtocol(ty),
                        span,
                    })
                } else {
                    Ok(TypeBound { kind: TypeBoundKind::Equality(ty), span })
                }
            }
            TypeKind::PureCallable(_) | TypeKind::Function { .. } | TypeKind::Rank2Function { .. } => Ok(TypeBound {
                kind: TypeBoundKind::Callable(ty),
                span,
            }),
            _ => Ok(TypeBound { kind: TypeBoundKind::Equality(ty), span }),
        }
    }

    /// Parse a capability list for capability-restricted types.
    ///
    /// Parses: `[Read, Write, Admin]` or `[Read | Write, Admin]`
    ///
    /// Grammar:
    /// ```ebnf
    /// capability_list = '[' , capability_item , { ',' , capability_item } , ']' ;
    /// capability_item = capability_name | capability_or_expr ;
    /// capability_name = 'Read' | 'Write' | ... | identifier ;
    /// capability_or_expr = capability_name , '|' , capability_name , { '|' , capability_name } ;
    /// ```
    ///
    /// Capability attenuation restricts a context to a subset of its operations.
    /// E.g., `Database with [Read]` restricts to read-only access. Sub-contexts (like
    /// `FS.ReadOnly`) are resolved at compile-time with zero runtime overhead.
    fn parse_capability_list(&mut self) -> ParseResult<verum_ast::expr::CapabilitySet> {
        use verum_ast::expr::{Capability, CapabilitySet};

        let start_pos = self.stream.position();

        // Expect '['
        self.stream.expect(TokenKind::LBracket)?;

        // E076: Empty capability list
        if self.stream.check(&TokenKind::RBracket) {
            return Err(ParseError::empty_capability(
                self.stream.make_span(start_pos),
            ));
        }

        let mut capabilities = Vec::new();

        // Parse first capability
        capabilities.push(self.parse_capability_name()?);

        // Parse additional capabilities separated by ','
        //
        // NOT the union form.  `capability_item = capability_name |
        // capability_or_expr` in the grammar, and `capability_or_expr`
        // is `A | B | C` — one slot satisfied by any of them, which the
        // language docs distinguish from the comma list.  Nothing here
        // implements it: `parse_capability_name` consumes one identifier
        // and returns, so `with [Read | Execute]` stops at the `|` and
        // reports an unclosed `]`.  `Capability` has no union variant to
        // parse into, and the meaning of the slot is a subtyping
        // question, not a parsing one.  Register row A78.
        while self.stream.consume(&TokenKind::Comma).is_some() {
            if !self.tick() || self.is_aborted() {
                break;
            }
            // E053: Double comma in capability list
            if self.stream.check(&TokenKind::Comma) {
                return Err(ParseError::double_comma_capability(
                    self.stream.make_span(start_pos),
                ));
            }
            // E054: Trailing comma in capability list
            if self.stream.check(&TokenKind::RBracket) {
                return Err(ParseError::trailing_comma_capability(
                    self.stream.make_span(start_pos),
                ));
            }
            capabilities.push(self.parse_capability_name()?);
        }

        // E075: Unclosed capability list
        if self.stream.consume(&TokenKind::RBracket).is_none() {
            return Err(ParseError::unclosed_capability(
                self.stream.make_span(start_pos),
            ));
        }

        let span = self.stream.make_span(start_pos);
        Ok(CapabilitySet::new(capabilities.into_iter().collect(), span))
    }

    /// Parse a single capability name.
    ///
    /// Handles both standard capabilities (Read, Write, etc.) and custom capabilities.
    /// Standard capabilities are recognized by name and converted to the appropriate enum variant.
    ///
    /// Grammar:
    /// ```ebnf
    /// capability_name = 'Read' | 'Write' | 'ReadWrite' | 'Admin' | 'Transaction'
    ///  | 'Network' | 'FileSystem' | 'Query' | 'Execute'
    ///  | 'Logging' | 'Metrics' | 'Config' | 'Cache' | 'Auth'
    ///  | identifier ;
    /// ```
    fn parse_capability_name(&mut self) -> ParseResult<verum_ast::expr::Capability> {
        use verum_ast::expr::Capability;

        let name = self.consume_ident()?;
        let span = self.stream.current_span();

        let capability = match name.as_str() {
            "Read" | "ReadOnly" => Capability::ReadOnly,
            "Write" | "WriteOnly" => Capability::WriteOnly,
            "ReadWrite" => Capability::ReadWrite,
            "Admin" => Capability::Admin,
            "Transaction" => Capability::Transaction,
            "Network" => Capability::Network,
            "FileSystem" => Capability::FileSystem,
            "Query" => Capability::Query,
            "Execute" => Capability::Execute,
            "Logging" => Capability::Logging,
            "Metrics" => Capability::Metrics,
            "Config" => Capability::Config,
            "Cache" => Capability::Cache,
            "Auth" => Capability::Auth,
            _ => Capability::Custom(name),
        };

        Ok(capability)
    }

    /// Parse associated type bindings for dyn protocol types.
    ///
    /// Parses comma-separated type bindings: Item = Int, State = String
    /// Used in: dyn Container<Item = Int> + Display
    ///
    /// Associated type bindings for dyn protocol types: `dyn Container<Item = Int> + Display`
    /// Grammar: type_bindings = type_binding , { ',' , type_binding } ;
    /// type_binding = identifier , '=' , type_expr ;
    fn parse_type_bindings(&mut self) -> ParseResult<List<TypeBinding>> {
        let bindings = self.comma_separated(|p| p.parse_type_binding())?;
        Ok(bindings.into_iter().collect::<List<_>>())
    }

    /// Parse a single type binding: Item = Int
    ///
    /// Single type binding: `Item = Int` — associates a concrete type with an associated type name
    fn parse_type_binding(&mut self) -> ParseResult<TypeBinding> {
        let start_pos = self.stream.position();

        // Parse the associated type name
        let name_span = self.stream.current_span();
        let name_text = self.consume_ident()?;
        let name = Ident::new(name_text, name_span);

        // Expect '='
        self.stream.expect(TokenKind::Eq)?;

        // Parse the bound type
        let ty = self.parse_type()?;

        let span = self.stream.make_span(start_pos);

        Ok(TypeBinding { name, ty, span })
    }

    /// Parse a where clause: where T: Protocol, U: Bound
    pub fn parse_where_clause(&mut self) -> ParseResult<WhereClause> {
        let start_pos = self.stream.position();

        self.stream.expect(TokenKind::Where)?;

        // E038: Empty where clause - `where {}`
        if self.stream.check(&TokenKind::LBrace) {
            return Err(ParseError::invalid_where_clause(
                "empty where clause",
                self.stream.current_span(),
            ));
        }

        let predicates = self.comma_separated(|p| p.parse_where_predicate())?;

        let span = self.stream.make_span(start_pos);
        Ok(WhereClause {
            predicates: predicates.into_iter().collect::<List<_>>(),
            span,
        })
    }

    /// Parse a where predicate with v6.0-BALANCED disambiguation.
    ///
    /// Where predicates disambiguate via keyword prefix:
    /// - `where type T: Protocol` — generic type constraint (type bound)
    /// - `where type A.Item = B` — associated type equality
    /// - `where value_expr` — value-level constraint (refinement predicate)
    ///  The `type` prefix distinguishes type bounds from value predicates.
    fn parse_where_predicate(&mut self) -> ParseResult<WherePredicate> {
        let start_pos = self.stream.position();

        // 1. Generic type constraint: where type T: Protocol
        //  or associated type equality: where type A.Item = B
        if self.stream.consume(&TokenKind::Type).is_some() {
            // Use parse_type_no_sigma to prevent `T: Clone` from being parsed as a sigma type.
            // In `where type T: Clone`, `T` is a type identifier and `: Clone` is a type bound,
            // not a sigma type pattern.
            let ty = self.parse_type_no_sigma()?;

            // Check for associated type equality: type A.Item = B
            if self.stream.check(&TokenKind::Eq) {
                self.stream.advance(); // consume '='
                let concrete_ty = self.parse_type_no_refinement()?;

                let span = self.stream.make_span(start_pos);
                return Ok(WherePredicate {
                    kind: WherePredicateKind::Type {
                        ty: ty.clone(),
                        bounds: vec![TypeBound {
                            kind: TypeBoundKind::Equality(concrete_ty),
                            span,
                        }]
                        .into_iter()
                        .collect::<List<_>>(),
                    },
                    span,
                });
            }

            // Regular type constraint: type T: Protocol
            self.stream.expect(TokenKind::Colon)?;

            // E038: Missing constraint after colon - `where type T: {}`
            if self.stream.check(&TokenKind::LBrace) || self.stream.check(&TokenKind::Where) {
                return Err(ParseError::invalid_where_clause(
                    "missing constraint after ':'",
                    self.stream.current_span(),
                ));
            }

            // E038: Invalid bound - `where type T: 123`
            if let Some(TokenKind::Integer(_))
            | Some(TokenKind::Float(_))
            | Some(TokenKind::Text(_)) = self.stream.peek_kind()
            {
                return Err(ParseError::invalid_where_clause(
                    "expected type constraint, found literal",
                    self.stream.current_span(),
                ));
            }

            let bounds = self.parse_type_bounds_or_type()?;

            let span = self.stream.make_span(start_pos);
            return Ok(WherePredicate {
                kind: WherePredicateKind::Type { ty, bounds },
                span,
            });
        }

        // 2. Meta-parameter refinement: where meta N > 0
        if self.stream.consume(&TokenKind::Meta).is_some() {
            // Use parse_expr_for_meta_predicate to avoid consuming `is` as pattern test operator.
            // This allows `type X where meta N > 0 is { ... }` to parse correctly.
            let constraint = self.parse_expr_for_meta_predicate()?;

            let span = self.stream.make_span(start_pos);
            return Ok(WherePredicate {
                kind: WherePredicateKind::Meta { constraint },
                span,
            });
        }

        // 3. Postcondition: where ensures result >= 0
        if self.stream.consume(&TokenKind::Ensures).is_some() {
            // Use parse_expr_no_struct to avoid consuming function body as struct literal
            let postcondition = self.parse_expr_no_struct()?;

            let span = self.stream.make_span(start_pos);
            return Ok(WherePredicate {
                kind: WherePredicateKind::Ensures { postcondition },
                span,
            });
        }

        // 4. Explicit value refinement: where value it > 0
        // Note: "value" is not a keyword, so we check for it as an identifier
        if self.is_ident()
            && let Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) = self.stream.peek()
        {
            if name.as_str() == "value" {
                self.stream.advance();
                // Use parse_expr_no_struct to avoid consuming function body as struct literal
                let predicate = self.parse_expr_no_struct()?;

                let span = self.stream.make_span(start_pos);
                return Ok(WherePredicate {
                    kind: WherePredicateKind::Value { predicate },
                    span,
                });
            }
        }

        // 6. Implicit type constraint: where T: Protocol (without "type" keyword)
        //  Also handles type equality: where T = U or T.Item = Int.
        // An equality belongs to the complete parsed type subject; a bare
        // parameter must not fall through into a value assignment predicate.
        {
            let checkpoint = self.stream.position();
            // Use parse_type_no_sigma to prevent `T: Eq` from being parsed as a sigma type.
            // In `where T: Eq`, `T` is a type identifier and `: Eq` is a type bound,
            // not a sigma type pattern.
            if let Ok(ty) = self.parse_type_no_sigma() {
                if self.stream.check(&TokenKind::Eq) {
                    self.stream.advance();
                    // The following brace belongs to the callable body, not
                    // to a refinement on the equality's right-hand type.
                    let concrete_ty = self.parse_type_no_refinement()?;
                    let span = self.stream.make_span(start_pos);
                    return Ok(WherePredicate {
                        kind: WherePredicateKind::Type {
                            ty,
                            bounds: std::iter::once(TypeBound {
                                kind: TypeBoundKind::Equality(concrete_ty), span,
                            }).collect::<List<_>>(),
                        },
                        span,
                    });
                }

                // Regular type constraint: T: Protocol
                if self.stream.check(&TokenKind::Colon) {
                    self.stream.advance();
                    let bounds = self.parse_type_bounds_or_type()?;

                    let span = self.stream.make_span(start_pos);
                    return Ok(WherePredicate {
                        kind: WherePredicateKind::Type { ty, bounds },
                        span,
                    });
                }
            }
            // Restore if we couldn't parse type constraint
            self.stream.reset_to(checkpoint);
        }

        // 7. Implicit value predicate: where x > 0 (without "value" keyword)
        // This is the fallback case for value refinement expressions
        // Use parse_expr_for_meta_predicate to avoid consuming `is` keyword as pattern test
        // operator. In where clause context, `is` is the type definition keyword that follows
        // the where clause (e.g., `where C > 0 is { ... }`), not a pattern test.
        let predicate = self.parse_expr_for_meta_predicate()?;
        let span = self.stream.make_span(start_pos);
        Ok(WherePredicate {
            kind: WherePredicateKind::Value { predicate },
            span,
        })
    }

    /// Parse context list: [Database, Logger, Auth]
    ///
    /// Verum uses a Context System for dependency injection, NOT algebraic effects.
    /// Contexts are declared with `using [...]` and provided with `provide`.
    /// Verum uses a Context System for dependency injection (NOT algebraic effects).
    /// Single context: `using Ctx` (brackets optional). Multiple: `using [Ctx1, Ctx2]`.
    fn parse_context_list(&mut self) -> ParseResult<List<Path>> {
        self.stream.expect(TokenKind::LBracket)?;

        let contexts = if self.stream.check(&TokenKind::RBracket) {
            Vec::new()
        } else {
            self.comma_separated(|p| p.parse_path())?
        };

        self.stream.expect(TokenKind::RBracket)?;

        if contexts.is_empty() {
            return Err(ParseError::invalid_syntax(
                "context list cannot be empty - use 'using [Context1, Context2]'",
                self.stream.current_span(),
            ));
        }

        Ok(contexts.into_iter().collect::<List<_>>())
    }

    /// Parse protocol type: impl Display + Debug or dyn Display + Debug
    fn parse_protocol_type(&mut self) -> ParseResult<Type> {
        let start_pos = self.stream.position();

        // Static protocol: impl Display + Debug
        // Note: Check both TokenKind::Implement and contextual keyword "impl"
        let is_impl = self.stream.consume(&TokenKind::Implement).is_some() || {
            if self.is_ident() {
                if let Some(Token {
                    kind: TokenKind::Ident(name),
                    ..
                }) = self.stream.peek()
                {
                    if name.as_str() == "impl" {
                        self.stream.advance();
                        true
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            }
        };

        if is_impl {
            let bounds = self.parse_type_bounds()?;
            let span = self.stream.make_span(start_pos);

            return Ok(Type::new(
                TypeKind::Bounded {
                    base: Box::new(Type::inferred(span)),
                    bounds,
                },
                span,
            ));
        }

        // Dynamic protocol: dyn Display + Debug
        // With optional associated type bindings: dyn Container<Item = Int> + Display
        // Retain protocol arguments separately from associated type equalities.
        if self.is_ident()
            && let Some(Token {
                kind: TokenKind::Ident(name),
                ..
            }) = self.stream.peek()
            && name.as_str() == "dyn"
        {
            self.stream.advance();

            // E096: Check for empty dyn - `dyn` without any protocol bounds
            if matches!(
                self.stream.peek_kind(),
                Some(TokenKind::RParen)
                    | Some(TokenKind::Semicolon)
                    | Some(TokenKind::Comma)
                    | Some(TokenKind::RBrace)
                    | Some(TokenKind::RBracket)
                    | Some(TokenKind::Eq)
                    | None
            ) {
                return Err(ParseError::dyn_no_protocol(
                    self.stream.make_span(start_pos),
                ));
            }

            let mut bounds = List::new();
            let mut bindings: Maybe<List<TypeBinding>> = Maybe::None;
            loop {
                let bound_start = self.stream.position();
                let negative = self.stream.consume(&TokenKind::Bang).is_some();
                let path = self.parse_path()?;
                let mut kind = if negative {
                    TypeBoundKind::NegativeProtocol(path.clone())
                } else {
                    TypeBoundKind::Protocol(path.clone())
                };
                if self.stream.check(&TokenKind::Lt) {
                    let is_binding = matches!(self.stream.peek_nth_kind(1), Some(TokenKind::Ident(_)))
                        && self.stream.peek_nth_kind(2) == Some(&TokenKind::Eq);
                    if is_binding {
                        self.stream.advance();
                        let parsed = self.parse_type_bindings()?;
                        self.expect_gt()?;
                        bindings.get_or_insert_with(List::new).extend(parsed);
                    } else {
                        if negative {
                            return Err(ParseError::invalid_syntax(
                                "negative dynamic bounds cannot carry type arguments",
                                self.stream.make_span(bound_start),
                            ));
                        }
                        let args = self.parse_generic_args()?;
                        let base = Type::new(TypeKind::Path(path.clone()), path.span);
                        kind = TypeBoundKind::GenericProtocol(Type::new(
                            TypeKind::Generic { base: Heap::new(base), args: args.into() },
                            self.stream.make_span(bound_start),
                        ));
                    }
                }
                bounds.push(TypeBound { kind, span: self.stream.make_span(bound_start) });
                if self.stream.consume(&TokenKind::Plus).is_none() {
                    break;
                }
            }

            let span = self.stream.make_span(start_pos);

            return Ok(Type::new(
                TypeKind::DynProtocol {
                    bounds,
                    bindings,
                },
                span,
            ));
        }

        Err(ParseError::invalid_syntax(
            "expected protocol type",
            self.stream.current_span(),
        ))
    }

    /// Parse a kind expression for HKT kind annotations.
    ///
    /// Grammar:
    /// ```ebnf
    /// kind_expr = 'Type' , [ '->' , kind_expr ]
    ///  | '(' , kind_expr , ')' ;
    /// ```
    ///
    /// Examples:
    /// - `Type` → `KindAnnotation::Type`
    /// - `Type -> Type` → `Arrow(Type, Type)`
    /// - `Type -> Type -> Type` → `Arrow(Type, Arrow(Type, Type))`
    ///
    /// Called after the `:` in `F: Type -> Type`.
    /// The caller is responsible for having already confirmed that
    /// an arrow-kind expression starts next in the stream.
    fn starts_arrow_kind(&self) -> bool {
        let mut position = 0;
        let mut has_arrow = false;
        loop {
            match self.stream.peek_nth(position).map(|token| &token.kind) {
                Some(TokenKind::Ident(name)) if name.as_str() == "Type" => {}
                Some(TokenKind::LParen | TokenKind::RParen) => {}
                Some(TokenKind::RArrow) => has_arrow = true,
                _ => return has_arrow,
            }
            position += 1;
        }
    }

    fn parse_kind_annotation(&mut self) -> ParseResult<KindAnnotation> {
        let start_pos = self.stream.position();

        // Parenthesised kind: '(' kind_expr ')'
        if self.stream.consume(&TokenKind::LParen).is_some() {
            let inner = self.parse_kind_annotation()?;
            // Pre-capture span before the mutable `expect` call to satisfy the borrow checker.
            let paren_span = self.stream.make_span(start_pos);
            self.stream.expect(TokenKind::RParen).map_err(|_| {
                ParseError::invalid_syntax(
                    "expected `)` to close parenthesised kind expression",
                    paren_span,
                )
            })?;
            // After closing paren, check for arrow continuation
            return if self.stream.consume(&TokenKind::RArrow).is_some() {
                let rhs = self.parse_kind_annotation()?;
                Ok(KindAnnotation::Arrow(Box::new(inner), Box::new(rhs)))
            } else {
                Ok(inner)
            };
        }

        // Base kind: 'Type' — pre-capture span before the mutable `expect` call.
        let type_span = self.stream.make_span(start_pos);
        if !matches!(self.stream.peek_kind(), Some(TokenKind::Ident(name)) if name.as_str() == "Type") {
            return Err(ParseError::invalid_syntax(
                "expected `Type` in kind annotation (e.g. `F: Type -> Type`)",
                type_span,
            ));
        }
        self.stream.advance();

        // Check for arrow: '->' means this is an arrow kind
        if self.stream.consume(&TokenKind::RArrow).is_some() {
            let rhs = self.parse_kind_annotation()?;
            Ok(KindAnnotation::Arrow(
                Box::new(KindAnnotation::Type),
                Box::new(rhs),
            ))
        } else {
            Ok(KindAnnotation::Type)
        }
    }
}
