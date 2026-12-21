//! Visitor pattern for traversing the AST.
//!
//! This module provides a visitor trait that can be implemented to walk
//! the AST and perform transformations, analysis, or code generation.
//!
//! # Architecture
//!
//! The visitor system supports two traversal modes:
//!
//! 1. **Recursive Mode** (default): Simple, correct traversal using the call stack.
//!  Suitable for shallow ASTs and visitors that need postorder actions.
//!
//! 2. **Iterative Mode**: Stack-safe traversal using a heap-allocated work stack.
//!  Use this for preorder callbacks on deeply nested trees.
//!
//! ## Usage
//!
//! ### Simple Visitor (Recursive Mode)
//!
//! ```
//! use verum_ast::{Expr, Literal, Span, Visitor, walk_expr};
//!
//! struct ExprCounter { count: usize }
//!
//! impl Visitor for ExprCounter {
//!     fn visit_expr(&mut self, expr: &Expr) {
//!         self.count += 1;
//!         walk_expr(self, expr);
//!     }
//! }
//!
//! let root_expr = Expr::literal(Literal::int(1, Span::dummy()));
//! let mut counter = ExprCounter { count: 0 };
//! counter.visit_expr(&root_expr);
//! assert_eq!(counter.count, 1);
//! ```
//!
//! ### Deep AST Visitor (Iterative Mode)
//!
//! ```
//! use verum_ast::{Expr, Literal, Span};
//! use verum_ast::visitor::{IterativeCallbacks, VisitControl, traverse_expr_iteratively};
//!
//! struct Counter(usize);
//! impl IterativeCallbacks for Counter {
//!     fn enter_expr(&mut self, _expr: &Expr) -> VisitControl {
//!         self.0 += 1;
//!         VisitControl::Descend
//!     }
//! }
//! let root = Expr::literal(Literal::int(1, Span::dummy()));
//! let counter = traverse_expr_iteratively(Counter(0), &root)?;
//! assert_eq!(counter.0, 1);
//! # Ok::<(), verum_ast::visitor::VisitLimit>(())
//! ```
//!
//! # Design Notes
//!
//! The dual-mode design ensures:
//! - **Order**: Both modes enumerate children in the same order
//! - **Stack Safety**: Iterative mode prevents stack overflow
//! - **API Stability**: Existing code using recursive mode continues to work
//! - **No Unsafe**: Implementation uses safe Rust only
//!
//! Implements the visitor pattern for traversing all AST node types.

use crate::decl::{
    AxiomDecl, ContextDecl, ContextGroupDecl, FunctionBody, FunctionDecl, FunctionParam,
    FunctionParamKind, ImplDecl, ImplItemKind, ImplKind, Item, ItemKind, PredicateDecl, ProofBody,
    ProofStepKind, ProtocolDecl, ProtocolItemKind, TacticDecl, TacticExpr, TheoremDecl, TypeDecl,
    TypeDeclBody, VariantData,
};
use crate::expr::{
    ArrayExpr, Block, ComprehensionClause, ComprehensionClauseKind, ConditionKind, Expr, ExprKind,
    IfCondition, RecoverBody,
};
use crate::ffi::FFIBoundary;
use crate::literal::Literal;
use crate::pattern::{Pattern, PatternKind, VariantPatternData};
use crate::stmt::{Stmt, StmtKind};
use crate::ty::{
    GenericArg, GenericParam, GenericParamKind, Ident, Path, Type, TypeBound, TypeBoundKind,
    TypeKind, WhereClause, WherePredicate,
};
use verum_common::{List, Maybe};

// ============================================================================
// WORK ITEM ENUM
// ============================================================================

/// Work items for iterative AST traversal.
///
/// This enum represents all visitable AST node types. It enables stack-safe
/// traversal by storing pending work on the heap instead of the call stack.
#[derive(Clone, Copy, Debug)]
pub enum WorkItem<'a> {
    /// Expression node
    Expr(&'a Expr),
    /// Statement node
    Stmt(&'a Stmt),
    /// Block node
    Block(&'a Block),
    /// Pattern node
    Pattern(&'a Pattern),
    /// Type node
    Type(&'a Type),
    /// Item (top-level declaration)
    Item(&'a Item),
    /// Function declaration
    Function(&'a FunctionDecl),
    /// Type declaration
    TypeDecl(&'a TypeDecl),
    /// Protocol declaration
    Protocol(&'a ProtocolDecl),
    /// Implementation block
    Impl(&'a ImplDecl),
    /// Predicate declaration
    Predicate(&'a PredicateDecl),
    /// Context declaration
    Context(&'a ContextDecl),
    /// Context group declaration
    ContextGroup(&'a ContextGroupDecl),
    /// FFI boundary declaration
    FFIBoundary(&'a FFIBoundary),
    /// Theorem declaration
    Theorem(&'a TheoremDecl),
    /// Axiom declaration
    Axiom(&'a AxiomDecl),
    /// Tactic declaration
    Tactic(&'a TacticDecl),
    /// Tactic expression
    TacticExpr(&'a TacticExpr),
    /// Proof body
    ProofBody(&'a ProofBody),
    /// Where clause
    WhereClause(&'a WhereClause),
    /// Where predicate
    WherePredicate(&'a WherePredicate),
    /// View declaration
    View(&'a crate::decl::ViewDecl),
    /// View constructor
    ViewConstructor(&'a crate::decl::ViewConstructor),
    /// Function parameter
    FunctionParam(&'a FunctionParam),
    /// Literal leaf
    Literal(&'a Literal),
    /// Identifier leaf
    Ident(&'a Ident),
    /// Path leaf
    Path(&'a Path),
    /// Structured proof step
    ProofStep(&'a crate::decl::ProofStep),
    /// If condition (for iterative processing)
    IfCondition(&'a IfCondition),
    /// Comprehension clause (for iterative processing)
    ComprehensionClause(&'a ComprehensionClause),
}

// ============================================================================
// VISITOR TRAIT
// ============================================================================

/// A visitor for traversing the AST.
///
/// Implement this trait to walk the AST and perform custom operations
/// on each node. The default implementations recursively visit child nodes.
///
/// # Traversal Modes
///
/// This trait supports recursive traversal. For deeply nested ASTs use
/// [`IterativeCallbacks`] with [`IterativeVisitor`] instead.
pub trait Visitor: Sized {
    /// Visit an item.
    fn visit_item(&mut self, item: &Item) {
        walk_item(self, item);
    }

    /// Visit a function declaration.
    fn visit_function(&mut self, func: &FunctionDecl) {
        walk_function(self, func);
    }

    /// Visit a type declaration.
    fn visit_type_decl(&mut self, ty_decl: &TypeDecl) {
        walk_type_decl(self, ty_decl);
    }

    /// Visit a protocol declaration.
    fn visit_protocol(&mut self, protocol: &ProtocolDecl) {
        walk_protocol(self, protocol);
    }

    /// Visit an implementation block.
    fn visit_impl(&mut self, impl_decl: &ImplDecl) {
        walk_impl(self, impl_decl);
    }

    /// Visit a predicate declaration.
    fn visit_predicate(&mut self, predicate: &PredicateDecl) {
        walk_predicate(self, predicate);
    }

    /// Visit a context declaration.
    fn visit_context(&mut self, context: &ContextDecl) {
        walk_context(self, context);
    }

    /// Visit a context group declaration.
    fn visit_context_group(&mut self, context_group: &ContextGroupDecl) {
        walk_context_group(self, context_group);
    }

    /// Visit an FFI boundary declaration.
    fn visit_ffi_boundary(&mut self, ffi_boundary: &FFIBoundary) {
        walk_ffi_boundary(self, ffi_boundary);
    }

    /// Visit a theorem declaration.
    fn visit_theorem(&mut self, theorem: &TheoremDecl) {
        walk_theorem(self, theorem);
    }

    /// Visit an axiom declaration.
    fn visit_axiom(&mut self, axiom: &AxiomDecl) {
        walk_axiom(self, axiom);
    }

    /// Visit a tactic declaration.
    fn visit_tactic(&mut self, tactic: &TacticDecl) {
        walk_tactic(self, tactic);
    }

    /// Visit a view declaration (alternative pattern matching interface, v2.0+ planned).
    fn visit_view(&mut self, view: &crate::decl::ViewDecl) {
        walk_view(self, view);
    }

    /// Visit a view constructor (alternative pattern matching interface, v2.0+ planned).
    fn visit_view_constructor(&mut self, constructor: &crate::decl::ViewConstructor) {
        walk_view_constructor(self, constructor);
    }

    /// Visit a tactic expression.
    fn visit_tactic_expr(&mut self, tactic_expr: &TacticExpr) {
        walk_tactic_expr(self, tactic_expr);
    }

    /// Visit a proof body.
    fn visit_proof_body(&mut self, proof_body: &ProofBody) {
        walk_proof_body(self, proof_body);
    }

    /// Visit an expression.
    fn visit_expr(&mut self, expr: &Expr) {
        walk_expr(self, expr);
    }

    /// Visit a statement.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        walk_stmt(self, stmt);
    }

    /// Visit a pattern.
    fn visit_pattern(&mut self, pattern: &Pattern) {
        walk_pattern(self, pattern);
    }

    /// Visit a type.
    fn visit_type(&mut self, ty: &Type) {
        walk_type(self, ty);
    }

    /// Visit a literal.
    fn visit_literal(&mut self, _lit: &Literal) {
        // Literals are leaf nodes
    }

    /// Visit an identifier.
    fn visit_ident(&mut self, _ident: &Ident) {
        // Identifiers are leaf nodes
    }

    /// Visit a path.
    fn visit_path(&mut self, _path: &Path) {
        // Paths are currently treated as leaf nodes
    }

    /// Visit a block.
    fn visit_block(&mut self, block: &Block) {
        walk_block(self, block);
    }

    /// Visit a where clause.
    fn visit_where_clause(&mut self, where_clause: &WhereClause) {
        walk_where_clause(self, where_clause);
    }

    /// Visit a where predicate.
    fn visit_where_predicate(&mut self, predicate: &WherePredicate) {
        walk_where_predicate(self, predicate);
    }

    /// Visit a function parameter.
    fn visit_function_param(&mut self, param: &FunctionParam) {
        walk_function_param(self, param);
    }

    /// Visit an if condition.
    fn visit_if_condition(&mut self, condition: &IfCondition) {
        walk_if_condition(self, condition);
    }

    /// Visit a comprehension clause.
    fn visit_comprehension_clause(&mut self, clause: &ComprehensionClause) {
        walk_comprehension_clause(self, clause);
    }

    /// Visit a structured proof step.
    fn visit_proof_step(&mut self, step: &crate::decl::ProofStep) {
        walk_proof_step(self, step);
    }
}

/// An iterative callback chooses whether to schedule a node's children.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VisitControl {
    Descend,
    Prune,
}

/// The same child enumerators serve recursive and iterative walks. In
/// recursive mode each child is dispatched immediately. In iterative mode
/// the callback requests descent and the driver schedules borrowed children
/// only after the callback has returned.
macro_rules! walkers {
    ($($kind:ident($node:ty) => $visit:ident, $enter:ident, $walk:ident, $children:ident;)*) => {
        /// Preorder callbacks for [`IterativeVisitor`]. Override `enter` to
        /// handle all nodes or an individual `enter_*` method to specialize it.
        /// The driver owns the traversal, including descent and pruning.
        pub trait IterativeCallbacks {
            fn enter(&mut self, _node: WorkItem<'_>) -> VisitControl {
                VisitControl::Descend
            }

            $(fn $enter(&mut self, node: &$node) -> VisitControl {
                self.enter(WorkItem::$kind(node))
            })*

            fn enter_literal(&mut self, lit: &Literal) { self.enter(WorkItem::Literal(lit)); }
            fn enter_ident(&mut self, ident: &Ident) { self.enter(WorkItem::Ident(ident)); }
            fn enter_path(&mut self, path: &Path) { self.enter(WorkItem::Path(path)); }
        }

        $(
            #[doc = concat!("Walk the children of a `", stringify!($node), "`.")]
            pub fn $walk<V: Visitor>(visitor: &mut V, node: &$node) {
                let result = $children(&mut |child| {
                    child.visit(visitor);
                    Ok::<(), std::convert::Infallible>(())
                }, node);
                match result {
                    Ok(()) => {}
                    Err(never) => match never {},
                }
            }
        )*

        impl<'a> WorkItem<'a> {
            fn visit<V: Visitor>(self, visitor: &mut V) {
                match self {
                    $(Self::$kind(node) => visitor.$visit(node),)*
                    Self::Literal(lit) => visitor.visit_literal(lit),
                    Self::Ident(ident) => visitor.visit_ident(ident),
                    Self::Path(path) => visitor.visit_path(path),
                }
            }

            fn schedule<V: IterativeCallbacks>(
                self,
                visitor: &mut V,
                push: &mut impl FnMut(WorkItem<'a>) -> Result<(), VisitLimit>,
            ) -> Result<(), VisitLimit> {
                match self {
                    $(Self::$kind(node) => {
                        if visitor.$enter(node) == VisitControl::Descend {
                            $children(push, node)?;
                        }
                    })*
                    Self::Literal(lit) => visitor.enter_literal(lit),
                    Self::Ident(ident) => visitor.enter_ident(ident),
                    Self::Path(path) => visitor.enter_path(path),
                }
                Ok(())
            }
        }
    };
}

walkers! {
    Item(Item) => visit_item, enter_item, walk_item, item_children;
    Function(FunctionDecl) => visit_function, enter_function, walk_function, function_children;
    TypeDecl(TypeDecl) => visit_type_decl, enter_type_decl, walk_type_decl, type_decl_children;
    Protocol(ProtocolDecl) => visit_protocol, enter_protocol, walk_protocol, protocol_children;
    Impl(ImplDecl) => visit_impl, enter_impl, walk_impl, impl_children;
    Predicate(PredicateDecl) => visit_predicate, enter_predicate, walk_predicate, predicate_children;
    Context(ContextDecl) => visit_context, enter_context, walk_context, context_children;
    ContextGroup(ContextGroupDecl) => visit_context_group, enter_context_group, walk_context_group, context_group_children;
    Expr(Expr) => visit_expr, enter_expr, walk_expr, expr_children;
    Stmt(Stmt) => visit_stmt, enter_stmt, walk_stmt, stmt_children;
    Pattern(Pattern) => visit_pattern, enter_pattern, walk_pattern, pattern_children;
    Type(Type) => visit_type, enter_type, walk_type, type_children;
    Block(Block) => visit_block, enter_block, walk_block, block_children;
    IfCondition(IfCondition) => visit_if_condition, enter_if_condition, walk_if_condition, if_condition_children;
    ComprehensionClause(ComprehensionClause) => visit_comprehension_clause, enter_comprehension_clause, walk_comprehension_clause, comprehension_clause_children;
    WhereClause(WhereClause) => visit_where_clause, enter_where_clause, walk_where_clause, where_clause_children;
    WherePredicate(WherePredicate) => visit_where_predicate, enter_where_predicate, walk_where_predicate, where_predicate_children;
    FFIBoundary(FFIBoundary) => visit_ffi_boundary, enter_ffi_boundary, walk_ffi_boundary, ffi_boundary_children;
    Theorem(TheoremDecl) => visit_theorem, enter_theorem, walk_theorem, theorem_children;
    Axiom(AxiomDecl) => visit_axiom, enter_axiom, walk_axiom, axiom_children;
    Tactic(TacticDecl) => visit_tactic, enter_tactic, walk_tactic, tactic_children;
    TacticExpr(TacticExpr) => visit_tactic_expr, enter_tactic_expr, walk_tactic_expr, tactic_expr_children;
    ProofBody(ProofBody) => visit_proof_body, enter_proof_body, walk_proof_body, proof_body_children;
    ProofStep(crate::decl::ProofStep) => visit_proof_step, enter_proof_step, walk_proof_step, proof_step_children;
    View(crate::decl::ViewDecl) => visit_view, enter_view, walk_view, view_children;
    ViewConstructor(crate::decl::ViewConstructor) => visit_view_constructor, enter_view_constructor, walk_view_constructor, view_constructor_children;
    FunctionParam(FunctionParam) => visit_function_param, enter_function_param, walk_function_param, function_param_children;
}

/// The number of scheduled nodes would exceed the traversal budget.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VisitLimit {
    pub limit: usize,
}

impl std::fmt::Display for VisitLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "AST traversal exceeds its {}-node limit", self.limit)
    }
}

impl std::error::Error for VisitLimit {}

/// Preorder traversal in source order using a local work list.
///
/// Callbacks return [`VisitControl::Descend`] or [`VisitControl::Prune`].
/// For postorder actions that depend on child results use [`Visitor`].
/// Each walk defaults to the AST node budget from [`crate::source_definition::Limits`].
/// Use [`Self::with_node_limit`] to choose a different budget.
#[derive(Debug)]
pub struct IterativeVisitor<V> {
    inner: V,
    node_limit: usize,
}

impl<V: IterativeCallbacks> IterativeVisitor<V> {
    pub fn new(inner: V) -> Self {
        Self::with_node_limit(inner, crate::source_definition::Limits::default().nodes)
    }

    pub fn with_node_limit(inner: V, node_limit: usize) -> Self {
        Self { inner, node_limit }
    }

    pub fn node_limit(&self) -> usize {
        self.node_limit
    }

    pub fn inner(&self) -> &V {
        &self.inner
    }

    pub fn inner_mut(&mut self) -> &mut V {
        &mut self.inner
    }

    pub fn into_inner(self) -> V {
        self.inner
    }

    pub fn traverse_expr(&mut self, expr: &Expr) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Expr(expr))
    }

    pub fn traverse_stmt(&mut self, stmt: &Stmt) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Stmt(stmt))
    }

    pub fn traverse_block(&mut self, block: &Block) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Block(block))
    }

    pub fn traverse_item(&mut self, item: &Item) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Item(item))
    }

    pub fn traverse_pattern(&mut self, pattern: &Pattern) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Pattern(pattern))
    }

    pub fn traverse_type(&mut self, ty: &Type) -> Result<(), VisitLimit> {
        self.traverse(WorkItem::Type(ty))
    }

    /// Count visited and pending nodes, including leaf callbacks. Exhaustion
    /// immediately stops child enumeration and drops the queue. A caller may
    /// inspect partial observations, but only `Ok(())` denotes a complete walk.
    pub fn traverse(&mut self, root: WorkItem<'_>) -> Result<(), VisitLimit> {
        let limit = self.node_limit;
        let mut remaining = limit.checked_sub(1).ok_or(VisitLimit { limit })?;
        let mut stack = List::new();
        stack.push(root);
        while let Some(item) = stack.pop() {
            let first = stack.len();
            item.schedule(&mut self.inner, &mut |child| {
                remaining = remaining.checked_sub(1).ok_or(VisitLimit { limit })?;
                stack.push(child);
                Ok(())
            })?;
            // Pop the first child first without disturbing pending siblings.
            stack.as_mut_slice()[first..].reverse();
        }
        Ok(())
    }
}

macro_rules! visit_child {
    ($visitor:expr, $node:expr, $kind:ident) => {
        $visitor(WorkItem::$kind($node))?
    };
}

/// Walk an item, visiting all its children.
fn item_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    item: &'a Item,
) -> Result<(), E> {
    match &item.kind {
        ItemKind::Function(func) => visit_child!(visitor, func, Function),
        ItemKind::Type(ty_decl) => visit_child!(visitor, ty_decl, TypeDecl),
        ItemKind::Protocol(protocol) => visit_child!(visitor, protocol, Protocol),
        ItemKind::Impl(impl_decl) => visit_child!(visitor, impl_decl, Impl),
        ItemKind::Module(module) => {
            // Visit module-level context requirements
            for ctx_req in &module.contexts {
                visit_child!(visitor, &ctx_req.path, Path);
                for ty in &ctx_req.args {
                    visit_child!(visitor, ty, Type);
                }
            }
            // Visit module items
            if let Maybe::Some(items) = &module.items {
                for item in items {
                    visit_child!(visitor, item, Item);
                }
            }
        }
        ItemKind::Const(const_decl) => {
            visit_child!(visitor, &const_decl.ty, Type);
            visit_child!(visitor, &const_decl.value, Expr);
        }
        ItemKind::Static(static_decl) => {
            visit_child!(visitor, &static_decl.ty, Type);
            visit_child!(visitor, &static_decl.value, Expr);
        }
        ItemKind::Mount(_) => {}
        ItemKind::Meta(_) => {}
        ItemKind::Predicate(predicate) => visit_child!(visitor, predicate, Predicate),
        ItemKind::Context(context) => visit_child!(visitor, context, Context),
        ItemKind::ContextGroup(context_group) => visit_child!(visitor, context_group, ContextGroup),
        ItemKind::Layer(_) => { /* no-op */ }
        ItemKind::FFIBoundary(ffi_boundary) => visit_child!(visitor, ffi_boundary, FFIBoundary),

        // Formal proofs (v2.0+ extension)
        ItemKind::Theorem(theorem) => visit_child!(visitor, theorem, Theorem),
        ItemKind::Lemma(lemma) => visit_child!(visitor, lemma, Theorem),
        ItemKind::Corollary(corollary) => visit_child!(visitor, corollary, Theorem),
        ItemKind::Axiom(axiom) => visit_child!(visitor, axiom, Axiom),
        ItemKind::Tactic(tactic) => visit_child!(visitor, tactic, Tactic),

        // View patterns (v2.0+ planned)
        ItemKind::View(view) => visit_child!(visitor, view, View),

        // Extern block (FFI functions grouped by ABI)
        ItemKind::ExternBlock(extern_block) => {
            for func in &extern_block.functions {
                visit_child!(visitor, func, Function);
            }
        }

        // Active pattern declarations (F#-style pattern matchers)
        ItemKind::Pattern(pattern_decl) => {
            visit_child!(visitor, &pattern_decl.name, Ident);
            for param in &pattern_decl.type_params {
                visit_child!(visitor, param, FunctionParam);
            }
            for param in &pattern_decl.params {
                visit_child!(visitor, param, FunctionParam);
            }
            visit_child!(visitor, &pattern_decl.return_type, Type);
            visit_child!(visitor, &pattern_decl.body, Expr);
        }
    }
    Ok(())
}

/// Walk a function declaration.
fn function_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    func: &'a FunctionDecl,
) -> Result<(), E> {
    visit_child!(visitor, &func.name, Ident);
    walk_generic_parameters(visitor, &func.generics)?;

    for param in &func.params {
        visit_child!(visitor, param, FunctionParam);
    }

    if let Maybe::Some(return_type) = &func.return_type {
        visit_child!(visitor, return_type, Type);
    }

    // Visit throws clause error types
    if let Maybe::Some(throws) = &func.throws_clause {
        for error_ty in &throws.error_types {
            visit_child!(visitor, error_ty, Type);
        }
    }

    // Visit generic where clause (where type T: Protocol)
    if let Maybe::Some(where_clause) = &func.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }

    // Visit meta where clause (where meta N > 0)
    if let Maybe::Some(meta_where) = &func.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }

    if let Maybe::Some(body) = &func.body {
        match body {
            FunctionBody::Block(block) => visit_child!(visitor, block, Block),
            FunctionBody::Expr(expr) => visit_child!(visitor, expr, Expr),
        }
    }
    Ok(())
}

/// Walk a type declaration.
fn type_decl_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    ty_decl: &'a TypeDecl,
) -> Result<(), E> {
    visit_child!(visitor, &ty_decl.name, Ident);
    walk_generic_parameters(visitor, &ty_decl.generics)?;

    // Visit generic where clause (where type T: Protocol)
    if let Maybe::Some(where_clause) = &ty_decl.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }

    // Visit meta where clause (where meta N > 0)
    if let Maybe::Some(meta_where) = &ty_decl.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }

    match &ty_decl.body {
        TypeDeclBody::Alias(ty) => visit_child!(visitor, ty, Type),
        TypeDeclBody::Record(fields) => {
            for field in fields {
                visit_child!(visitor, &field.ty, Type);
            }
        }
        TypeDeclBody::Variant(variants) => {
            for variant in variants {
                if let Maybe::Some(data) = &variant.data {
                    match data {
                        VariantData::Tuple(types) => {
                            for ty in types {
                                visit_child!(visitor, ty, Type);
                            }
                        }
                        VariantData::Record(fields) => {
                            for field in fields {
                                visit_child!(visitor, &field.ty, Type);
                            }
                        }
                    }
                }
            }
        }
        TypeDeclBody::Newtype(ty) => visit_child!(visitor, ty, Type),
        TypeDeclBody::Tuple(types) => {
            for ty in types {
                visit_child!(visitor, ty, Type);
            }
        }
        TypeDeclBody::Protocol(protocol_body) => {
            // Visit extended protocols
            for extend_type in &protocol_body.extends {
                visit_child!(visitor, extend_type, Type);
            }
            // Visit protocol items
            for item in &protocol_body.items {
                match &item.kind {
                    crate::decl::ProtocolItemKind::Function { decl, default_impl } => {
                        visit_child!(visitor, decl, Function);
                        if let Maybe::Some(body) = default_impl {
                            match body {
                                crate::decl::FunctionBody::Block(block) => {
                                    visit_child!(visitor, block, Block);
                                }
                                crate::decl::FunctionBody::Expr(expr) => {
                                    visit_child!(visitor, expr, Expr);
                                }
                            }
                        }
                    }
                    crate::decl::ProtocolItemKind::Type {
                        name,
                        type_params,
                        bounds,
                        where_clause,
                        default_type,
                    } => {
                        visit_child!(visitor, name, Ident);
                        walk_generic_parameters(visitor, type_params)?;
                        walk_type_bounds(visitor, bounds)?;
                        if let Some(clause) = where_clause {
                            visit_child!(visitor, clause, WhereClause);
                        }
                        if let Some(ty) = default_type {
                            visit_child!(visitor, ty, Type);
                        }
                    }
                    crate::decl::ProtocolItemKind::Const { name, ty } => {
                        visit_child!(visitor, name, Ident);
                        visit_child!(visitor, ty, Type);
                    }
                    crate::decl::ProtocolItemKind::Axiom(axiom_decl) => {
                        visit_child!(visitor, &axiom_decl.name, Ident);
                        visit_child!(visitor, axiom_decl.proposition.as_ref(), Expr);
                    }
                }
            }
        }
        TypeDeclBody::Unit => {}
        TypeDeclBody::SigmaTuple(types) => {
            for ty in types {
                visit_child!(visitor, ty, Type);
            }
        }
        TypeDeclBody::Inductive(variants) => {
            for variant in variants {
                if let Maybe::Some(data) = &variant.data {
                    match data {
                        VariantData::Tuple(types) => {
                            for ty in types {
                                visit_child!(visitor, ty, Type);
                            }
                        }
                        VariantData::Record(fields) => {
                            for field in fields {
                                visit_child!(visitor, &field.ty, Type);
                            }
                        }
                    }
                }
            }
        }
        TypeDeclBody::Quotient { base, relation } => {
            visit_child!(visitor, base, Type);
            visit_child!(visitor, relation.as_ref(), Expr);
        }
        TypeDeclBody::Coinductive(protocol_body) => {
            for extend_type in &protocol_body.extends {
                visit_child!(visitor, extend_type, Type);
            }
            for item in &protocol_body.items {
                match &item.kind {
                    crate::decl::ProtocolItemKind::Function { decl, default_impl } => {
                        visit_child!(visitor, decl, Function);
                        if let Maybe::Some(body) = default_impl {
                            match body {
                                crate::decl::FunctionBody::Block(block) => {
                                    visit_child!(visitor, block, Block);
                                }
                                crate::decl::FunctionBody::Expr(expr) => {
                                    visit_child!(visitor, expr, Expr);
                                }
                            }
                        }
                    }
                    crate::decl::ProtocolItemKind::Type {
                        name,
                        type_params,
                        bounds,
                        where_clause,
                        default_type,
                    } => {
                        visit_child!(visitor, name, Ident);
                        walk_generic_parameters(visitor, type_params)?;
                        walk_type_bounds(visitor, bounds)?;
                        if let Some(clause) = where_clause {
                            visit_child!(visitor, clause, WhereClause);
                        }
                        if let Some(ty) = default_type {
                            visit_child!(visitor, ty, Type);
                        }
                    }
                    crate::decl::ProtocolItemKind::Const { name, ty } => {
                        visit_child!(visitor, name, Ident);
                        visit_child!(visitor, ty, Type);
                    }
                    crate::decl::ProtocolItemKind::Axiom(axiom_decl) => {
                        visit_child!(visitor, &axiom_decl.name, Ident);
                        visit_child!(visitor, axiom_decl.proposition.as_ref(), Expr);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Walk a protocol declaration.
fn protocol_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    protocol: &'a ProtocolDecl,
) -> Result<(), E> {
    visit_child!(visitor, &protocol.name, Ident);
    walk_generic_parameters(visitor, &protocol.generics)?;

    // Visit generic where clause (where type T: Protocol)
    if let Maybe::Some(where_clause) = &protocol.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }

    // Visit meta where clause (where meta N > 0)
    if let Maybe::Some(meta_where) = &protocol.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }

    for item in &protocol.items {
        match &item.kind {
            ProtocolItemKind::Function { decl, default_impl } => {
                visit_child!(visitor, decl, Function);
                if let Maybe::Some(body) = default_impl {
                    match body {
                        FunctionBody::Block(block) => visit_child!(visitor, block, Block),
                        FunctionBody::Expr(expr) => visit_child!(visitor, expr, Expr),
                    }
                }
            }
            ProtocolItemKind::Type {
                name,
                type_params,
                bounds,
                where_clause,
                default_type,
            } => {
                visit_child!(visitor, name, Ident);
                walk_generic_parameters(visitor, type_params)?;
                walk_type_bounds(visitor, bounds)?;
                if let Some(clause) = where_clause {
                    visit_child!(visitor, clause, WhereClause);
                }
                if let Some(ty) = default_type {
                    visit_child!(visitor, ty, Type);
                }
            }
            ProtocolItemKind::Axiom(axiom_decl) => {
                visit_child!(visitor, axiom_decl.proposition.as_ref(), Expr);
            }
            ProtocolItemKind::Const { ty, .. } => {
                visit_child!(visitor, ty, Type);
            }
        }
    }
    Ok(())
}

/// Walk an implementation block.
fn impl_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    impl_decl: &'a ImplDecl,
) -> Result<(), E> {
    walk_generic_parameters(visitor, &impl_decl.generics)?;
    match &impl_decl.kind {
        ImplKind::Inherent(ty) => visit_child!(visitor, ty, Type),
        ImplKind::Protocol { for_type, .. } => visit_child!(visitor, for_type, Type),
    }

    // Visit generic where clause (where type T: Protocol)
    if let Maybe::Some(where_clause) = &impl_decl.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }

    // Visit meta where clause (where meta N > 0)
    if let Maybe::Some(meta_where) = &impl_decl.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }

    for item in &impl_decl.items {
        match &item.kind {
            ImplItemKind::Function(func) => visit_child!(visitor, func, Function),
            ImplItemKind::Type { ty, .. } => visit_child!(visitor, ty, Type),
            ImplItemKind::Const { ty, value, .. } => {
                visit_child!(visitor, ty, Type);
                visit_child!(visitor, value, Expr);
            }
            ImplItemKind::Proof { axiom_name, tactic } => {
                visit_child!(visitor, axiom_name, Ident);
                visit_child!(visitor, tactic, TacticExpr);
            }
        }
    }
    Ok(())
}

/// Walk a predicate declaration.
fn predicate_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    predicate: &'a PredicateDecl,
) -> Result<(), E> {
    visit_child!(visitor, &predicate.name, Ident);

    for param in &predicate.params {
        visit_child!(visitor, param, FunctionParam);
    }

    visit_child!(visitor, &predicate.return_type, Type);
    visit_child!(visitor, &predicate.body, Expr);
    Ok(())
}

/// Walk a context declaration.
fn context_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    context: &'a ContextDecl,
) -> Result<(), E> {
    visit_child!(visitor, &context.name, Ident);

    for method in context.methods.iter() {
        visit_child!(visitor, method, Function);
    }
    Ok(())
}

/// Walk a context group declaration.
fn context_group_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    context_group: &'a ContextGroupDecl,
) -> Result<(), E> {
    visit_child!(visitor, &context_group.name, Ident);
    // Context names are just Text values, no need to visit them
    Ok(())
}

/// Walk an expression, visiting all its children.
fn expr_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    expr: &'a Expr,
) -> Result<(), E> {
    match &expr.kind {
        ExprKind::Literal(lit) => visit_child!(visitor, lit, Literal),
        ExprKind::Path(path) => visit_child!(visitor, path, Path),
        ExprKind::Binary { left, right, .. } => {
            visit_child!(visitor, left.as_ref(), Expr);
            visit_child!(visitor, right.as_ref(), Expr);
        }
        ExprKind::Unary { expr: inner, .. } => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::NamedArg { value, .. } => {
            visit_child!(visitor, value.as_ref(), Expr);
        }
        ExprKind::Call {
            func,
            type_args,
            args,
        } => {
            visit_child!(visitor, func.as_ref(), Expr);
            for type_arg in type_args.iter() {
                match type_arg {
                    GenericArg::Type(ty) => visit_child!(visitor, ty, Type),
                    GenericArg::Const(e) => visit_child!(visitor, e, Expr),
                    GenericArg::Lifetime(_) => {}
                    GenericArg::Binding(binding) => visit_child!(visitor, &binding.ty, Type),
                }
            }
            for arg in args.iter() {
                visit_child!(visitor, arg, Expr);
            }
        }
        ExprKind::MethodCall {
            receiver,
            method,
            type_args,
            args,
        } => {
            visit_child!(visitor, receiver.as_ref(), Expr);
            visit_child!(visitor, method, Ident);
            for type_arg in type_args.iter() {
                match type_arg {
                    GenericArg::Type(ty) => visit_child!(visitor, ty, Type),
                    GenericArg::Const(e) => visit_child!(visitor, e, Expr),
                    GenericArg::Lifetime(_) => {}
                    GenericArg::Binding(binding) => visit_child!(visitor, &binding.ty, Type),
                }
            }
            for arg in args.iter() {
                visit_child!(visitor, arg, Expr);
            }
        }
        ExprKind::Field { expr: inner, field } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            visit_child!(visitor, field, Ident);
        }
        ExprKind::OptionalChain { expr: inner, field } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            visit_child!(visitor, field, Ident);
        }
        ExprKind::TupleIndex { expr: inner, .. } => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Index { expr: inner, index } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            visit_child!(visitor, index.as_ref(), Expr);
        }
        ExprKind::Pipeline { left, right } => {
            visit_child!(visitor, left.as_ref(), Expr);
            visit_child!(visitor, right.as_ref(), Expr);
        }
        ExprKind::NullCoalesce { left, right } => {
            visit_child!(visitor, left.as_ref(), Expr);
            visit_child!(visitor, right.as_ref(), Expr);
        }
        ExprKind::Cast { expr: inner, ty } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            visit_child!(visitor, ty, Type);
        }
        ExprKind::Try(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::TryBlock(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::TryRecover { try_block, recover } => {
            visit_child!(visitor, try_block.as_ref(), Expr);
            match recover {
                RecoverBody::MatchArms { arms, .. } => {
                    for arm in arms.iter() {
                        visit_child!(visitor, &arm.pattern, Pattern);
                        if let Maybe::Some(guard) = &arm.guard {
                            visit_child!(visitor, guard.as_ref(), Expr);
                        }
                        visit_child!(visitor, arm.body.as_ref(), Expr);
                    }
                }
                RecoverBody::Closure { param, body, .. } => {
                    visit_child!(visitor, &param.pattern, Pattern);
                    if let Maybe::Some(ty) = &param.ty {
                        visit_child!(visitor, ty, Type);
                    }
                    visit_child!(visitor, body.as_ref(), Expr);
                }
            }
        }
        ExprKind::TryFinally {
            try_block,
            finally_block,
        } => {
            visit_child!(visitor, try_block.as_ref(), Expr);
            visit_child!(visitor, finally_block.as_ref(), Expr);
        }
        ExprKind::TryRecoverFinally {
            try_block,
            recover,
            finally_block,
        } => {
            visit_child!(visitor, try_block.as_ref(), Expr);
            match recover {
                RecoverBody::MatchArms { arms, .. } => {
                    for arm in arms.iter() {
                        visit_child!(visitor, &arm.pattern, Pattern);
                        if let Maybe::Some(guard) = &arm.guard {
                            visit_child!(visitor, guard.as_ref(), Expr);
                        }
                        visit_child!(visitor, arm.body.as_ref(), Expr);
                    }
                }
                RecoverBody::Closure { param, body, .. } => {
                    visit_child!(visitor, &param.pattern, Pattern);
                    if let Maybe::Some(ty) = &param.ty {
                        visit_child!(visitor, ty, Type);
                    }
                    visit_child!(visitor, body.as_ref(), Expr);
                }
            }
            visit_child!(visitor, finally_block.as_ref(), Expr);
        }
        ExprKind::Tuple(exprs) => {
            for e in exprs.iter() {
                visit_child!(visitor, e, Expr);
            }
        }
        ExprKind::Array(array_expr) => match array_expr {
            ArrayExpr::List(exprs) => {
                for e in exprs.iter() {
                    visit_child!(visitor, e, Expr);
                }
            }
            ArrayExpr::Repeat { value, count } => {
                visit_child!(visitor, value.as_ref(), Expr);
                visit_child!(visitor, count.as_ref(), Expr);
            }
        },
        ExprKind::Comprehension {
            expr: inner,
            clauses,
        }
        | ExprKind::StreamComprehension {
            expr: inner,
            clauses,
        }
        | ExprKind::SetComprehension {
            expr: inner,
            clauses,
        }
        | ExprKind::GeneratorComprehension {
            expr: inner,
            clauses,
        } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            for clause in clauses.iter() {
                visit_child!(visitor, clause, ComprehensionClause);
            }
        }
        ExprKind::MapComprehension {
            key_expr,
            value_expr,
            clauses,
        } => {
            visit_child!(visitor, key_expr.as_ref(), Expr);
            visit_child!(visitor, value_expr.as_ref(), Expr);
            for clause in clauses.iter() {
                visit_child!(visitor, clause, ComprehensionClause);
            }
        }
        ExprKind::Record { fields, base, .. } => {
            for field in fields.iter() {
                if let Maybe::Some(value) = &field.value {
                    visit_child!(visitor, value, Expr);
                }
            }
            if let Maybe::Some(base_expr) = base {
                visit_child!(visitor, base_expr.as_ref(), Expr);
            }
        }
        ExprKind::InterpolatedString { exprs, .. } => {
            for e in exprs.iter() {
                visit_child!(visitor, e, Expr);
            }
        }
        ExprKind::TensorLiteral {
            elem_type, data, ..
        } => {
            visit_child!(visitor, elem_type, Type);
            visit_child!(visitor, data.as_ref(), Expr);
        }
        ExprKind::MapLiteral { entries } => {
            for (key, value) in entries.iter() {
                visit_child!(visitor, key, Expr);
                visit_child!(visitor, value, Expr);
            }
        }
        ExprKind::SetLiteral { elements } => {
            for elem in elements.iter() {
                visit_child!(visitor, elem, Expr);
            }
        }
        ExprKind::Block(block) => {
            visit_child!(visitor, block, Block);
        }
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            visit_child!(visitor, condition, IfCondition);
            visit_child!(visitor, then_branch, Block);
            if let Maybe::Some(else_expr) = else_branch {
                visit_child!(visitor, else_expr.as_ref(), Expr);
            }
        }
        ExprKind::Match { expr: inner, arms } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            for arm in arms.iter() {
                visit_child!(visitor, &arm.pattern, Pattern);
                if let Maybe::Some(guard) = &arm.guard {
                    visit_child!(visitor, guard.as_ref(), Expr);
                }
                visit_child!(visitor, arm.body.as_ref(), Expr);
            }
        }
        ExprKind::Loop {
            label: _,
            body,
            invariants,
        } => {
            for inv in invariants.iter() {
                visit_child!(visitor, inv, Expr);
            }
            visit_child!(visitor, body, Block);
        }
        ExprKind::While {
            label: _,
            condition,
            body,
            invariants,
            decreases,
        } => {
            visit_child!(visitor, condition.as_ref(), Expr);
            for inv in invariants.iter() {
                visit_child!(visitor, inv, Expr);
            }
            for dec in decreases.iter() {
                visit_child!(visitor, dec, Expr);
            }
            visit_child!(visitor, body, Block);
        }
        ExprKind::For {
            label: _,
            pattern,
            iter,
            body,
            invariants,
            decreases,
        } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, iter.as_ref(), Expr);
            for inv in invariants.iter() {
                visit_child!(visitor, inv, Expr);
            }
            for dec in decreases.iter() {
                visit_child!(visitor, dec, Expr);
            }
            visit_child!(visitor, body, Block);
        }
        ExprKind::ForAwait {
            label: _,
            pattern,
            async_iterable,
            body,
            invariants,
            decreases,
        } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, async_iterable.as_ref(), Expr);
            for inv in invariants.iter() {
                visit_child!(visitor, inv, Expr);
            }
            for dec in decreases.iter() {
                visit_child!(visitor, dec, Expr);
            }
            visit_child!(visitor, body, Block);
        }
        ExprKind::Break { label: _, value } | ExprKind::Return(value) => {
            if let Maybe::Some(e) = value {
                visit_child!(visitor, e.as_ref(), Expr);
            }
        }
        ExprKind::Continue { label: _ } => {}
        ExprKind::Throw(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Yield(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Typeof(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Closure {
            params,
            return_type,
            body,
            ..
        } => {
            for param in params {
                visit_child!(visitor, &param.pattern, Pattern);
                if let Maybe::Some(ty) = &param.ty {
                    visit_child!(visitor, ty, Type);
                }
            }
            if let Maybe::Some(ty) = return_type {
                visit_child!(visitor, ty, Type);
            }
            visit_child!(visitor, body.as_ref(), Expr);
        }
        ExprKind::Async(block) | ExprKind::Unsafe(block) | ExprKind::Meta(block) => {
            visit_child!(visitor, block, Block);
        }
        ExprKind::Quote { .. } => {
            // Quote expressions contain raw token trees, not AST nodes to visit
            // Token trees are processed separately during meta function expansion
        }
        ExprKind::StageEscape { stage: _, expr } => {
            // Stage escape contains an expression to evaluate at the specified stage
            visit_child!(visitor, expr.as_ref(), Expr);
        }
        ExprKind::Lift { expr } => {
            // Lift contains an expression to lift into the current stage
            visit_child!(visitor, expr.as_ref(), Expr);
        }
        ExprKind::Await(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Inject { type_path } => {
            visit_child!(visitor, type_path, Path);
        }
        ExprKind::Spawn {
            expr: inner,
            contexts,
        } => {
            for context in contexts {
                visit_child!(visitor, &context.path, Path);
                for ty in &context.args {
                    visit_child!(visitor, ty, Type);
                }
            }
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Select { arms, .. } => {
            for arm in arms.iter() {
                if let Maybe::Some(ref pattern) = arm.pattern {
                    visit_child!(visitor, pattern, Pattern);
                }
                if let Maybe::Some(ref future) = arm.future {
                    visit_child!(visitor, future.as_ref(), Expr);
                }
                if let Maybe::Some(ref guard) = arm.guard {
                    visit_child!(visitor, guard.as_ref(), Expr);
                }
                visit_child!(visitor, &arm.body, Expr);
            }
        }
        ExprKind::UseContext {
            context,
            handler,
            body,
        } => {
            visit_child!(visitor, context, Path);
            visit_child!(visitor, handler.as_ref(), Expr);
            visit_child!(visitor, body.as_ref(), Expr);
        }
        ExprKind::Range { start, end, .. } => {
            if let Maybe::Some(start_expr) = start {
                visit_child!(visitor, start_expr.as_ref(), Expr);
            }
            if let Maybe::Some(end_expr) = end {
                visit_child!(visitor, end_expr.as_ref(), Expr);
            }
        }
        ExprKind::Forall { bindings, body } => {
            for binding in bindings {
                visit_child!(visitor, &binding.pattern, Pattern);
                if let Maybe::Some(ty) = &binding.ty {
                    visit_child!(visitor, ty, Type);
                }
                if let Maybe::Some(domain) = &binding.domain {
                    visit_child!(visitor, domain, Expr);
                }
                if let Maybe::Some(guard) = &binding.guard {
                    visit_child!(visitor, guard, Expr);
                }
            }
            visit_child!(visitor, body.as_ref(), Expr);
        }
        ExprKind::Exists { bindings, body } => {
            for binding in bindings {
                visit_child!(visitor, &binding.pattern, Pattern);
                if let Maybe::Some(ty) = &binding.ty {
                    visit_child!(visitor, ty, Type);
                }
                if let Maybe::Some(domain) = &binding.domain {
                    visit_child!(visitor, domain, Expr);
                }
                if let Maybe::Some(guard) = &binding.guard {
                    visit_child!(visitor, guard, Expr);
                }
            }
            visit_child!(visitor, body.as_ref(), Expr);
        }
        ExprKind::Paren(inner) => {
            visit_child!(visitor, inner.as_ref(), Expr);
        }
        ExprKind::Is {
            expr: inner,
            pattern,
            ..
        } => {
            visit_child!(visitor, inner.as_ref(), Expr);
            visit_child!(visitor, pattern, Pattern);
        }
        ExprKind::MacroCall { path, .. } => {
            visit_child!(visitor, path, Path);
            // MacroArgs are unparsed token trees, no need to visit
        }
        ExprKind::Attenuate { context, .. } => {
            visit_child!(visitor, context.as_ref(), Expr);
        }
        ExprKind::TypeProperty { ty, .. } => {
            visit_child!(visitor, ty, Type);
        }
        ExprKind::TypeExpr(ty) => {
            visit_child!(visitor, ty, Type);
        }
        ExprKind::TypeBound { type_param, bound } => {
            visit_child!(visitor, type_param, Ident);
            visit_child!(visitor, bound, Type);
        }
        ExprKind::MetaFunction { name, args, .. } => {
            visit_child!(visitor, name, Ident);
            for arg in args.iter() {
                visit_child!(visitor, arg, Expr);
            }
        }
        ExprKind::Nursery {
            options,
            body,
            on_cancel,
            recover,
            ..
        } => {
            // Visit timeout expression if present
            if let Maybe::Some(timeout) = &options.timeout {
                visit_child!(visitor, timeout, Expr);
            }
            // Visit max_tasks expression if present
            if let Maybe::Some(max) = &options.max_tasks {
                visit_child!(visitor, max, Expr);
            }
            // Visit the body block
            for stmt in body.stmts.iter() {
                visit_child!(visitor, stmt, Stmt);
            }
            if let Maybe::Some(expr) = &body.expr {
                visit_child!(visitor, expr, Expr);
            }
            // Visit on_cancel block if present
            if let Maybe::Some(cancel_block) = on_cancel {
                for stmt in cancel_block.stmts.iter() {
                    visit_child!(visitor, stmt, Stmt);
                }
                if let Maybe::Some(expr) = &cancel_block.expr {
                    visit_child!(visitor, expr, Expr);
                }
            }
            // Visit recover body if present
            if let Maybe::Some(recover_body) = recover {
                match recover_body {
                    crate::expr::RecoverBody::MatchArms { arms, .. } => {
                        for arm in arms.iter() {
                            visit_child!(visitor, &arm.pattern, Pattern);
                            if let Maybe::Some(guard) = &arm.guard {
                                visit_child!(visitor, guard, Expr);
                            }
                            visit_child!(visitor, &arm.body, Expr);
                        }
                    }
                    crate::expr::RecoverBody::Closure { param, body, .. } => {
                        visit_child!(visitor, &param.pattern, Pattern);
                        visit_child!(visitor, body, Expr);
                    }
                }
            }
        }
        // Inline assembly expression
        ExprKind::InlineAsm { operands, .. } => {
            for operand in operands.iter() {
                match &operand.kind {
                    crate::expr::AsmOperandKind::In { expr, .. } => {
                        visit_child!(visitor, expr.as_ref(), Expr);
                    }
                    crate::expr::AsmOperandKind::Out { place, .. } => {
                        visit_child!(visitor, place.as_ref(), Expr);
                    }
                    crate::expr::AsmOperandKind::InOut { place, .. } => {
                        visit_child!(visitor, place.as_ref(), Expr);
                    }
                    crate::expr::AsmOperandKind::InLateOut {
                        in_expr, out_place, ..
                    } => {
                        visit_child!(visitor, in_expr.as_ref(), Expr);
                        visit_child!(visitor, out_place.as_ref(), Expr);
                    }
                    crate::expr::AsmOperandKind::Sym { path } => {
                        visit_child!(visitor, path, Path);
                    }
                    crate::expr::AsmOperandKind::Const { expr } => {
                        visit_child!(visitor, expr.as_ref(), Expr);
                    }
                    crate::expr::AsmOperandKind::Clobber { .. } => {}
                }
            }
        }
        // Stream literal expression: stream[1, 2, 3, ...] or stream[0..100]
        // Stream comprehension expressions
        ExprKind::StreamLiteral(stream_lit) => match &stream_lit.kind {
            crate::expr::StreamLiteralKind::Elements { elements, .. } => {
                for elem in elements.iter() {
                    visit_child!(visitor, elem, Expr);
                }
            }
            crate::expr::StreamLiteralKind::Range { start, end, .. } => {
                visit_child!(visitor, start.as_ref(), Expr);
                if let Maybe::Some(end_expr) = end {
                    visit_child!(visitor, end_expr.as_ref(), Expr);
                }
            }
        },
        // Destructuring assignment: (a, b) = expr
        // Algebraic effect handler expression (experimental)
        ExprKind::DestructuringAssign { pattern, value, .. } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, value.as_ref(), Expr);
        }
        // Calculational proof block
        ExprKind::CalcBlock(_) => {
            // Steps contain expressions but we don't walk proof constructs yet
        }
        // Copattern body: visit each arm's body expression
        ExprKind::CopatternBody { arms, .. } => {
            for arm in arms.iter() {
                visit_child!(visitor, arm.body.as_ref(), Expr);
            }
        }
    }
    Ok(())
}

/// Walk a statement, visiting all its children.
fn stmt_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    stmt: &'a Stmt,
) -> Result<(), E> {
    match &stmt.kind {
        StmtKind::Let { pattern, ty, value } => {
            visit_child!(visitor, pattern, Pattern);
            if let Maybe::Some(ty) = ty {
                visit_child!(visitor, ty, Type);
            }
            if let Maybe::Some(value) = value {
                visit_child!(visitor, value, Expr);
            }
        }
        StmtKind::LetElse {
            pattern,
            ty,
            value,
            else_block,
        } => {
            visit_child!(visitor, pattern, Pattern);
            if let Maybe::Some(ty) = ty {
                visit_child!(visitor, ty, Type);
            }
            visit_child!(visitor, value, Expr);
            visit_child!(visitor, else_block, Block);
        }
        StmtKind::Expr { expr, .. } => {
            visit_child!(visitor, expr, Expr);
        }
        StmtKind::Item(item) => visit_child!(visitor, item, Item),
        StmtKind::Defer(expr) => {
            visit_child!(visitor, expr, Expr);
        }
        StmtKind::Errdefer(expr) => {
            visit_child!(visitor, expr, Expr);
        }
        StmtKind::Provide { value, .. } => {
            visit_child!(visitor, value, Expr);
        }
        StmtKind::ProvideScope { value, block, .. } => {
            visit_child!(visitor, value, Expr);
            visit_child!(visitor, block, Expr);
        }
        StmtKind::Empty => {}
    }
    Ok(())
}

/// Walk a pattern.
fn pattern_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    pattern: &'a Pattern,
) -> Result<(), E> {
    match &pattern.kind {
        PatternKind::Wildcard | PatternKind::Rest => {}
        PatternKind::Ident {
            name, subpattern, ..
        } => {
            visit_child!(visitor, name, Ident);
            if let Maybe::Some(subpat) = subpattern {
                visit_child!(visitor, subpat.as_ref(), Pattern);
            }
        }
        PatternKind::Literal(lit) => visit_child!(visitor, lit, Literal),
        PatternKind::Tuple(patterns) | PatternKind::Array(patterns) => {
            for pat in patterns {
                visit_child!(visitor, pat, Pattern);
            }
        }
        PatternKind::Slice {
            before,
            rest,
            after,
        } => {
            for pat in before {
                visit_child!(visitor, pat, Pattern);
            }
            if let Maybe::Some(rest_pat) = rest {
                visit_child!(visitor, rest_pat.as_ref(), Pattern);
            }
            for pat in after {
                visit_child!(visitor, pat, Pattern);
            }
        }
        PatternKind::Record { path, fields, .. } => {
            visit_child!(visitor, path, Path);
            for field in fields {
                if let Maybe::Some(pat) = &field.pattern {
                    visit_child!(visitor, pat, Pattern);
                }
            }
        }
        PatternKind::Variant { path, data } => {
            visit_child!(visitor, path, Path);
            if let Maybe::Some(data) = data {
                match data {
                    VariantPatternData::Tuple(patterns) => {
                        for pat in patterns {
                            visit_child!(visitor, pat, Pattern);
                        }
                    }
                    VariantPatternData::Record { fields, .. } => {
                        for field in fields {
                            if let Maybe::Some(pat) = &field.pattern {
                                visit_child!(visitor, pat, Pattern);
                            }
                        }
                    }
                }
            }
        }
        PatternKind::Or(patterns) => {
            for pat in patterns {
                visit_child!(visitor, pat, Pattern);
            }
        }
        PatternKind::Reference { inner, .. } => visit_child!(visitor, inner.as_ref(), Pattern),
        PatternKind::Range { .. } => {}
        PatternKind::Paren(pat) => visit_child!(visitor, pat.as_ref(), Pattern),
        PatternKind::View {
            view_function,
            pattern,
        } => {
            visit_child!(visitor, view_function, Expr);
            visit_child!(visitor, pattern.as_ref(), Pattern);
        }
        PatternKind::Active {
            name,
            params,
            bindings,
        } => {
            visit_child!(visitor, name, Ident);
            for arg in params {
                visit_child!(visitor, arg, Expr);
            }
            for binding in bindings {
                visit_child!(visitor, binding, Pattern);
            }
        }
        PatternKind::And(patterns) => {
            for pat in patterns {
                visit_child!(visitor, pat, Pattern);
            }
        }
        PatternKind::TypeTest { binding, test_type } => {
            visit_child!(visitor, binding, Ident);
            visit_child!(visitor, test_type, Type);
        }
        // Stream pattern: stream[first, second, ...rest]
        // Stream pattern matching for lazy iterator destructuring
        PatternKind::Stream {
            head_patterns,
            rest,
        } => {
            for pat in head_patterns.iter() {
                visit_child!(visitor, pat, Pattern);
            }
            if let Maybe::Some(rest_ident) = rest {
                visit_child!(visitor, rest_ident, Ident);
            }
        }

        // Cons pattern: head :: tail
        PatternKind::Cons { head, tail } => {
            visit_child!(visitor, head.as_ref(), Pattern);
            visit_child!(visitor, tail.as_ref(), Pattern);
        }

        // Guard pattern: pattern if guard_expr
        // Spec: Rust RFC 3637 - Guard Patterns
        PatternKind::Guard { pattern, guard } => {
            visit_child!(visitor, pattern.as_ref(), Pattern);
            visit_child!(visitor, guard.as_ref(), Expr);
        }
    }
    Ok(())
}

/// Walk a type.
fn type_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    ty: &'a Type,
) -> Result<(), E> {
    match &ty.kind {
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Bool
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::Char
        | TypeKind::Text
        | TypeKind::Inferred
        | TypeKind::Unknown => {}
        TypeKind::Path(path) => visit_child!(visitor, path, Path),
        TypeKind::PathType { carrier, lhs, rhs } => {
            visit_child!(visitor, carrier.as_ref(), Type);
            visit_child!(visitor, lhs.as_ref(), Expr);
            visit_child!(visitor, rhs.as_ref(), Expr);
        }
        TypeKind::DependentApp {
            carrier,
            value_args,
        } => {
            visit_child!(visitor, carrier.as_ref(), Type);
            for arg in value_args.iter() {
                visit_child!(visitor, arg, Expr);
            }
        }
        TypeKind::Tuple(types) => {
            for ty in types.iter() {
                visit_child!(visitor, ty, Type);
            }
        }
        TypeKind::Array { element, size } => {
            visit_child!(visitor, element.as_ref(), Type);
            if let Some(size_expr) = size {
                visit_child!(visitor, size_expr.as_ref(), Expr);
            }
        }
        TypeKind::Slice(inner) => visit_child!(visitor, inner.as_ref(), Type),
        TypeKind::Function {
            params,
            return_type,
            ..
        } => {
            for param in params.iter() {
                visit_child!(visitor, param, Type);
            }
            visit_child!(visitor, return_type.as_ref(), Type);
        }
        TypeKind::Rank2Function {
            type_params: _,
            params,
            return_type,
            ..
        } => {
            // Note: type_params are local to this function type scope
            // We don't visit their bounds here as they're structural
            // Visit param and return types
            for param in params.iter() {
                visit_child!(visitor, param, Type);
            }
            visit_child!(visitor, return_type.as_ref(), Type);
        }
        TypeKind::Reference { inner, .. }
        | TypeKind::CheckedReference { inner, .. }
        | TypeKind::UnsafeReference { inner, .. }
        | TypeKind::Ownership { inner, .. }
        | TypeKind::Pointer { inner, .. }
        | TypeKind::VolatilePointer { inner, .. } => visit_child!(visitor, inner.as_ref(), Type),
        TypeKind::Generic { base, args } => {
            visit_child!(visitor, base.as_ref(), Type);
            for arg in args.iter() {
                match arg {
                    GenericArg::Type(ty) => visit_child!(visitor, ty, Type),
                    GenericArg::Const(expr) => visit_child!(visitor, expr, Expr),
                    GenericArg::Lifetime(_) => {}
                    GenericArg::Binding(binding) => visit_child!(visitor, &binding.ty, Type),
                }
            }
        }
        TypeKind::Qualified {
            self_ty,
            trait_ref,
            assoc_name,
        } => {
            visit_child!(visitor, self_ty.as_ref(), Type);
            visit_child!(visitor, trait_ref, Path);
            visit_child!(visitor, assoc_name, Ident);
        }
        TypeKind::Refined { base, predicate } => {
            visit_child!(visitor, base.as_ref(), Type);
            visit_child!(visitor, &predicate.expr, Expr);
        }
        TypeKind::Bounded { base, .. } => visit_child!(visitor, base.as_ref(), Type),
        TypeKind::DynProtocol { bindings, .. } => {
            if let Maybe::Some(bindings) = bindings {
                for binding in bindings.iter() {
                    visit_child!(visitor, &binding.ty, Type);
                }
            }
        }
        TypeKind::GenRef { inner } => {
            visit_child!(visitor, inner.as_ref(), Type);
        }
        TypeKind::TypeConstructor { .. } => {
            // Type constructors are leaf nodes (higher-kinded type placeholders)
        }
        TypeKind::Tensor {
            element,
            shape,
            layout: _,
        } => {
            visit_child!(visitor, element.as_ref(), Type);
            for dim_expr in shape.iter() {
                visit_child!(visitor, dim_expr, Expr);
            }
        }
        TypeKind::Existential { name, .. } => {
            visit_child!(visitor, name, Ident);
            // Bounds would be visited through TypeBound visitor if needed
        }
        TypeKind::AssociatedType { base, assoc } => {
            visit_child!(visitor, base.as_ref(), Type);
            visit_child!(visitor, assoc, Ident);
        }
        TypeKind::CapabilityRestricted { base, capabilities } => {
            visit_child!(visitor, base.as_ref(), Type);
            // Visit each capability (capabilities are leaf nodes with identifiers)
            for cap in &capabilities.capabilities {
                // Capabilities are enum variants, not AST nodes that need visiting.
                // The capability names are embedded in the enum, so no explicit traversal needed.
                let _ = cap; // Acknowledge the capability exists
            }
        }
        TypeKind::Record { fields, .. } => {
            for field in fields.iter() {
                visit_child!(visitor, &field.name, Ident);
                visit_child!(visitor, &field.ty, Type);
            }
        }
        TypeKind::Universe { .. } => {
            // Universe types (Type : Type_n) have no children to visit
        }
        TypeKind::Meta { inner } => {
            visit_child!(visitor, inner.as_ref(), Type);
        }
        TypeKind::PureCallable(function) => visit_child!(visitor, function.as_ref(), Type),
        TypeKind::CallableInput { name, domain } => {
            visit_child!(visitor, name, Ident);
            visit_child!(visitor, domain.as_ref(), Type);
        }
        TypeKind::TypeLambda { params, body } => {
            for param in params.iter() {
                visit_child!(visitor, param, Ident);
            }
            visit_child!(visitor, body.as_ref(), Type);
        }
    }
    Ok(())
}

/// Walk a block, visiting all its children.
fn block_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    block: &'a Block,
) -> Result<(), E> {
    for stmt in block.stmts.iter() {
        visit_child!(visitor, stmt, Stmt);
    }
    if let Maybe::Some(expr) = &block.expr {
        visit_child!(visitor, expr.as_ref(), Expr);
    }
    Ok(())
}

/// Internal helper for walking if conditions.
fn if_condition_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    condition: &'a IfCondition,
) -> Result<(), E> {
    for cond in condition.conditions.iter() {
        match cond {
            ConditionKind::Expr(expr) => {
                visit_child!(visitor, expr, Expr);
            }
            ConditionKind::Let { pattern, value } => {
                visit_child!(visitor, pattern, Pattern);
                visit_child!(visitor, value, Expr);
            }
        }
    }
    Ok(())
}

/// Internal helper for walking comprehension clauses.
fn comprehension_clause_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    clause: &'a ComprehensionClause,
) -> Result<(), E> {
    match &clause.kind {
        ComprehensionClauseKind::For { pattern, iter } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, iter, Expr);
        }
        ComprehensionClauseKind::If(expr) => {
            visit_child!(visitor, expr, Expr);
        }
        ComprehensionClauseKind::Let { pattern, ty, value } => {
            visit_child!(visitor, pattern, Pattern);
            if let Maybe::Some(ty) = ty {
                visit_child!(visitor, ty, Type);
            }
            visit_child!(visitor, value, Expr);
        }
    }
    Ok(())
}

/// Walk a where clause.
/// Mount statement for importing names into scope.#where-clause-disambiguation
fn where_clause_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    where_clause: &'a WhereClause,
) -> Result<(), E> {
    for predicate in where_clause.predicates.iter() {
        visit_child!(visitor, predicate, WherePredicate);
    }
    Ok(())
}

/// Walk a where predicate.
/// Mount statement for importing names into scope.#where-clause-disambiguation
///
/// Handles all four where clause forms in v6.0-BALANCED:
/// 1. `where type T: Protocol` - Generic type constraints
/// 2. `where meta N > 0` - Meta-parameter refinements
/// 3. `where value it > 0` - Value refinements
/// 4. `where ensures result >= 0` - Postconditions
fn where_predicate_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    predicate: &'a WherePredicate,
) -> Result<(), E> {
    use crate::ty::WherePredicateKind;

    match &predicate.kind {
        // 1. Generic type constraint: where type T: Protocol
        WherePredicateKind::Type { ty, bounds } => {
            visit_child!(visitor, ty, Type);
            walk_type_bounds(visitor, bounds)?;
        }

        // 2. Meta-parameter refinement: where meta N > 0
        WherePredicateKind::Meta { constraint } => {
            visit_child!(visitor, constraint, Expr);
        }

        // 3. Value refinement: where value it > 0
        WherePredicateKind::Value { predicate } => {
            visit_child!(visitor, predicate, Expr);
        }

        // 4. Postcondition: where ensures result >= 0
        WherePredicateKind::Ensures { postcondition } => {
            visit_child!(visitor, postcondition, Expr);
        }
        WherePredicateKind::ReceiverResults(_)
        | WherePredicateKind::CallableResults(_)
        | WherePredicateKind::PureCallableResults(_)
        | WherePredicateKind::ProtocolPureCallableResults
        | WherePredicateKind::CheckedPureWrites
        | WherePredicateKind::ProtocolPureWrites
        | WherePredicateKind::CheckedPureOutput
        | WherePredicateKind::ConsumedResults(_)
        | WherePredicateKind::ConsumedReceiverResults(_)
        | WherePredicateKind::ConsumedApplications(_)
        | WherePredicateKind::ImplementationReceiverApplications(_)
        | WherePredicateKind::DelegatedReceiverResults(_)
        | WherePredicateKind::BorrowedCallbackResults(_)
        | WherePredicateKind::RetainedCallbackResults(_)
        | WherePredicateKind::NestedCallbackResults(_)
        | WherePredicateKind::CapturedCallbackResults { .. }
        | WherePredicateKind::ConsumedFactoryResult(_)
        | WherePredicateKind::ReceiverWrites(_)
        | WherePredicateKind::BorrowedParameterResults(_)
        | WherePredicateKind::AwaitedParameterResults { .. }
        | WherePredicateKind::StaticBorrowedParameterResults(_)
        | WherePredicateKind::ImplementationParameterResults(_)
        | WherePredicateKind::SharedReceiverOrigin(_)
        | WherePredicateKind::SharedReceiverMappers(_)
        | WherePredicateKind::PayloadOnlyInputs(_)
        | WherePredicateKind::ForwardedBorrowedCall(_)
        | WherePredicateKind::ReborrowedFieldCall(_)
        | WherePredicateKind::ConsumedReceiverBorrows => {}
    }
    Ok(())
}

fn walk_generic_parameters<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    parameters: &'a [GenericParam],
) -> Result<(), E> {
    for parameter in parameters {
        match &parameter.kind {
            GenericParamKind::Type {
                name,
                bounds,
                default,
            } => {
                visit_child!(visitor, name, Ident);
                walk_type_bounds(visitor, bounds)?;
                if let Some(ty) = default {
                    visit_child!(visitor, ty, Type);
                }
            }
            GenericParamKind::HigherKinded { name, bounds, .. }
            | GenericParamKind::KindAnnotated { name, bounds, .. } => {
                visit_child!(visitor, name, Ident);
                walk_type_bounds(visitor, bounds)?;
            }
            GenericParamKind::Const { name, ty } => {
                visit_child!(visitor, name, Ident);
                visit_child!(visitor, ty, Type);
            }
            GenericParamKind::Meta {
                name,
                ty,
                refinement,
            } => {
                visit_child!(visitor, name, Ident);
                visit_child!(visitor, ty, Type);
                if let Some(expr) = refinement {
                    visit_child!(visitor, expr, Expr);
                }
            }
            GenericParamKind::Context { name } | GenericParamKind::Level { name } => {
                visit_child!(visitor, name, Ident);
            }
            GenericParamKind::Lifetime { .. } => {}
        }
    }
    Ok(())
}

/// Associated bounds can contain further bounds. Keep their traversal off
/// the call stack while sending each type through the visitor's normal hook.
fn walk_type_bounds<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    bounds: &'a [TypeBound],
) -> Result<(), E> {
    let mut pending: smallvec::SmallVec<[_; 4]> = bounds.iter().rev().collect();
    while let Some(bound) = pending.pop() {
        match &bound.kind {
            TypeBoundKind::Protocol(path) | TypeBoundKind::NegativeProtocol(path) => {
                visit_child!(visitor, path, Path);
            }
            TypeBoundKind::Equality(ty)
            | TypeBoundKind::GenericProtocol(ty)
            | TypeBoundKind::Callable(ty) => {
                visit_child!(visitor, ty, Type);
            }
            TypeBoundKind::AssociatedTypeBound {
                type_path,
                assoc_name,
                bounds,
            } => {
                visit_child!(visitor, type_path, Path);
                visit_child!(visitor, assoc_name, Ident);
                pending.extend(bounds.iter().rev());
            }
            TypeBoundKind::AssociatedTypeEquality {
                type_path,
                assoc_name,
                eq_type,
            } => {
                visit_child!(visitor, type_path, Path);
                visit_child!(visitor, assoc_name, Ident);
                visit_child!(visitor, eq_type, Type);
            }
        }
    }
    Ok(())
}

/// Walk an FFI boundary declaration.
///
/// Visits all functions and their contract expressions within the boundary.
/// Walk an FFI boundary declaration (compile-time specification for C ABI interop).
fn ffi_boundary_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    ffi_boundary: &'a FFIBoundary,
) -> Result<(), E> {
    visit_child!(visitor, &ffi_boundary.name, Ident);

    // Visit each FFI function in the boundary
    for ffi_func in ffi_boundary.functions.iter() {
        // Visit function signature types
        for (param_name, param_type) in ffi_func.signature.params.iter() {
            visit_child!(visitor, param_name, Ident);
            visit_child!(visitor, param_type, Type);
        }
        visit_child!(visitor, &ffi_func.signature.return_type, Type);

        // Visit preconditions
        for require_expr in ffi_func.requires.iter() {
            visit_child!(visitor, require_expr, Expr);
        }

        // Visit postconditions
        for ensure_expr in ffi_func.ensures.iter() {
            visit_child!(visitor, ensure_expr, Expr);
        }

        // Visit error protocol expressions
        match &ffi_func.error_protocol {
            crate::ffi::ErrorProtocol::None => {}
            crate::ffi::ErrorProtocol::Errno => {}
            crate::ffi::ErrorProtocol::ReturnCode(expr) => {
                visit_child!(visitor, expr, Expr);
            }
            crate::ffi::ErrorProtocol::ReturnValue(expr) => {
                visit_child!(visitor, expr, Expr);
            }
            crate::ffi::ErrorProtocol::ReturnValueWithErrno(expr) => {
                visit_child!(visitor, expr, Expr);
            }
            crate::ffi::ErrorProtocol::Exception => {}
        }
    }
    Ok(())
}

// ==================== Formal Proofs Visitors (v2.0+ extension) ====================

/// Walk a theorem declaration.
///
/// Visits theorem parameters, proposition, where clauses, and proof body.
/// Walk a theorem declaration including its proposition and proof body.
fn theorem_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    theorem: &'a TheoremDecl,
) -> Result<(), E> {
    visit_child!(visitor, &theorem.name, Ident);

    // Visit parameters
    for param in &theorem.params {
        visit_child!(visitor, param, FunctionParam);
    }

    // Visit proposition
    visit_child!(visitor, &theorem.proposition, Expr);

    // Visit where clauses
    if let Maybe::Some(where_clause) = &theorem.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }
    if let Maybe::Some(meta_where) = &theorem.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }

    // Visit proof body
    if let Maybe::Some(proof_body) = &theorem.proof {
        visit_child!(visitor, proof_body, ProofBody);
    }
    Ok(())
}

/// Walk an axiom declaration.
///
/// Visits axiom parameters, proposition, and where clauses.
fn axiom_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    axiom: &'a AxiomDecl,
) -> Result<(), E> {
    visit_child!(visitor, &axiom.name, Ident);

    // Visit parameters
    for param in &axiom.params {
        visit_child!(visitor, param, FunctionParam);
    }

    // Visit proposition
    visit_child!(visitor, &axiom.proposition, Expr);

    // Visit where clauses
    if let Maybe::Some(where_clause) = &axiom.generic_where_clause {
        visit_child!(visitor, where_clause, WhereClause);
    }
    if let Maybe::Some(meta_where) = &axiom.meta_where_clause {
        visit_child!(visitor, meta_where, WhereClause);
    }
    Ok(())
}

/// Walk a tactic declaration.
///
/// Visits tactic body.
/// Walk a tactic declaration including parameters and tactic body.
fn tactic_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    tactic: &'a TacticDecl,
) -> Result<(), E> {
    use crate::decl::TacticBody;

    visit_child!(visitor, &tactic.name, Ident);

    // Visit tactic body
    match &tactic.body {
        TacticBody::Simple(tactic_expr) => {
            visit_child!(visitor, tactic_expr, TacticExpr);
        }
        TacticBody::Block(tactics) => {
            for tactic_expr in tactics {
                visit_child!(visitor, tactic_expr, TacticExpr);
            }
        }
    }
    Ok(())
}

/// Walk a tactic expression.
///
/// Visits all sub-expressions within a tactic.
/// Walk proof body structures including tactics, have/show steps, and case analysis.
fn tactic_expr_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    tactic_expr: &'a TacticExpr,
) -> Result<(), E> {
    match tactic_expr {
        TacticExpr::Trivial
        | TacticExpr::Assumption
        | TacticExpr::Reflexivity
        | TacticExpr::Ring
        | TacticExpr::Field
        | TacticExpr::Omega
        | TacticExpr::Blast
        | TacticExpr::Split
        | TacticExpr::Left
        | TacticExpr::Right
        | TacticExpr::Compute
        | TacticExpr::Done
        | TacticExpr::Admit
        | TacticExpr::Sorry
        | TacticExpr::Contradiction => {
            // Leaf tactics
        }

        TacticExpr::Intro(idents) => {
            for ident in idents {
                visit_child!(visitor, ident, Ident);
            }
        }

        TacticExpr::Apply { lemma, args } => {
            visit_child!(visitor, lemma, Expr);
            for arg in args {
                visit_child!(visitor, arg, Expr);
            }
        }

        TacticExpr::Rewrite {
            hypothesis,
            at_target,
            ..
        } => {
            visit_child!(visitor, hypothesis, Expr);
            if let Maybe::Some(target) = at_target {
                visit_child!(visitor, target, Ident);
            }
        }

        TacticExpr::Simp { lemmas, at_target } => {
            for lemma in lemmas {
                visit_child!(visitor, lemma, Expr);
            }
            if let Maybe::Some(target) = at_target {
                visit_child!(visitor, target, Ident);
            }
        }

        TacticExpr::Auto { with_hints } => {
            for hint in with_hints {
                visit_child!(visitor, hint, Ident);
            }
        }

        TacticExpr::Smt { .. } => {
            // SMT configuration, no expressions
        }

        TacticExpr::Exists(expr) => {
            visit_child!(visitor, expr, Expr);
        }

        TacticExpr::CasesOn(ident) | TacticExpr::InductionOn(ident) => {
            visit_child!(visitor, ident, Ident);
        }

        TacticExpr::Exact(expr) => {
            visit_child!(visitor, expr, Expr);
        }

        TacticExpr::Unfold(idents) => {
            for ident in idents {
                visit_child!(visitor, ident, Ident);
            }
        }

        TacticExpr::Try(inner)
        | TacticExpr::Repeat(inner)
        | TacticExpr::AllGoals(inner)
        | TacticExpr::Focus(inner) => {
            visit_child!(visitor, inner.as_ref(), TacticExpr);
        }

        TacticExpr::TryElse { body, fallback } => {
            visit_child!(visitor, body.as_ref(), TacticExpr);
            visit_child!(visitor, fallback.as_ref(), TacticExpr);
        }

        TacticExpr::Seq(tactics) | TacticExpr::Alt(tactics) => {
            for tactic in tactics {
                visit_child!(visitor, tactic, TacticExpr);
            }
        }

        TacticExpr::Named {
            name,
            generic_args,
            args,
        } => {
            visit_child!(visitor, name, Ident);
            for ty in generic_args {
                visit_child!(visitor, ty, Type);
            }
            for arg in args {
                visit_child!(visitor, arg, Expr);
            }
        }

        TacticExpr::Let { name, ty, value } => {
            visit_child!(visitor, name, Ident);
            if let Maybe::Some(t) = ty {
                visit_child!(visitor, t, Type);
            }
            visit_child!(visitor, value.as_ref(), Expr);
        }

        TacticExpr::Match { scrutinee, arms } => {
            visit_child!(visitor, scrutinee.as_ref(), Expr);
            for arm in arms {
                visit_child!(visitor, &arm.pattern, Pattern);
                if let Maybe::Some(g) = &arm.guard {
                    visit_child!(visitor, g.as_ref(), Expr);
                }
                visit_child!(visitor, arm.body.as_ref(), TacticExpr);
            }
        }

        TacticExpr::Fail { message } => {
            visit_child!(visitor, message.as_ref(), Expr);
        }

        TacticExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visit_child!(visitor, cond.as_ref(), Expr);
            visit_child!(visitor, then_branch.as_ref(), TacticExpr);
            if let Maybe::Some(e) = else_branch {
                visit_child!(visitor, e.as_ref(), TacticExpr);
            }
        }
    }
    Ok(())
}

/// Walk a proof body.
///
/// Visits all expressions and tactics within a proof.
/// Walk proof body structures including tactics, have/show steps, and case analysis.
fn proof_body_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    proof_body: &'a ProofBody,
) -> Result<(), E> {
    match proof_body {
        ProofBody::Term(expr) => {
            visit_child!(visitor, expr, Expr);
        }

        ProofBody::Tactic(tactic_expr) => {
            visit_child!(visitor, tactic_expr, TacticExpr);
        }

        ProofBody::Structured(structure) => {
            walk_proof_structure(visitor, structure)?;
        }

        ProofBody::ByMethod(method) => {
            walk_proof_method(visitor, method)?;
        }
    }
    Ok(())
}

/// Walk a structured proof.
fn walk_proof_structure<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    structure: &'a crate::decl::ProofStructure,
) -> Result<(), E> {
    for step in &structure.steps {
        visit_child!(visitor, step, ProofStep);
    }

    if let Maybe::Some(conclusion) = &structure.conclusion {
        visit_child!(visitor, conclusion, TacticExpr);
    }
    Ok(())
}

/// Walk a proof step.
fn proof_step_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    step: &'a crate::decl::ProofStep,
) -> Result<(), E> {
    match &step.kind {
        ProofStepKind::Have {
            name,
            proposition,
            justification,
        } => {
            visit_child!(visitor, name, Ident);
            visit_child!(visitor, proposition, Expr);
            visit_child!(visitor, justification, TacticExpr);
        }

        ProofStepKind::Show {
            proposition,
            justification,
        } => {
            visit_child!(visitor, proposition, Expr);
            visit_child!(visitor, justification, TacticExpr);
        }

        ProofStepKind::Suffices {
            proposition,
            justification,
        } => {
            visit_child!(visitor, proposition, Expr);
            visit_child!(visitor, justification, TacticExpr);
        }

        ProofStepKind::Let { pattern, ty, value } => {
            visit_child!(visitor, pattern, Pattern);
            if let Maybe::Some(ty) = ty {
                visit_child!(visitor, ty, Type);
            }
            visit_child!(visitor, value, Expr);
        }

        ProofStepKind::Obtain { pattern, from } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, from, Expr);
        }

        ProofStepKind::Calc(calc_chain) => {
            visit_child!(visitor, &calc_chain.start, Expr);
            for calc_step in &calc_chain.steps {
                visit_child!(visitor, &calc_step.target, Expr);
                visit_child!(visitor, &calc_step.justification, TacticExpr);
            }
        }

        ProofStepKind::Cases { scrutinee, cases } => {
            visit_child!(visitor, scrutinee, Expr);
            for case in cases {
                visit_child!(visitor, &case.pattern, Pattern);
                for step in &case.proof {
                    visit_child!(visitor, step, ProofStep);
                }
            }
        }

        ProofStepKind::Focus {
            goal_index: _,
            steps,
        } => {
            for step in steps {
                visit_child!(visitor, step, ProofStep);
            }
        }

        ProofStepKind::Tactic(tactic) => {
            visit_child!(visitor, tactic, TacticExpr);
        }
    }
    Ok(())
}

/// Walk a proof method.
fn walk_proof_method<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    method: &'a crate::decl::ProofMethod,
) -> Result<(), E> {
    use crate::decl::ProofMethod;

    match method {
        ProofMethod::Induction { on, cases } => {
            if let Maybe::Some(ident) = on {
                visit_child!(visitor, ident, Ident);
            }
            for case in cases {
                visit_child!(visitor, &case.pattern, Pattern);
                for step in &case.proof {
                    visit_child!(visitor, step, ProofStep);
                }
            }
        }

        ProofMethod::Cases { on, cases } => {
            visit_child!(visitor, on, Expr);
            for case in cases {
                visit_child!(visitor, &case.pattern, Pattern);
                for step in &case.proof {
                    visit_child!(visitor, step, ProofStep);
                }
            }
        }

        ProofMethod::Contradiction { assumption, proof } => {
            visit_child!(visitor, assumption, Ident);
            for step in proof {
                visit_child!(visitor, step, ProofStep);
            }
        }

        ProofMethod::StrongInduction { on, cases } => {
            visit_child!(visitor, on, Ident);
            for case in cases {
                visit_child!(visitor, &case.pattern, Pattern);
                for step in &case.proof {
                    visit_child!(visitor, step, ProofStep);
                }
            }
        }

        ProofMethod::WellFoundedInduction {
            relation,
            on,
            cases,
        } => {
            visit_child!(visitor, relation, Expr);
            visit_child!(visitor, on, Ident);
            for case in cases {
                visit_child!(visitor, &case.pattern, Pattern);
                for step in &case.proof {
                    visit_child!(visitor, step, ProofStep);
                }
            }
        }
    }
    Ok(())
}

/// Walk a view declaration.
///
/// Visits view name, parameter/return types, and constructors.
/// Walk view declarations (alternative pattern interfaces, v2.0+ planned).
fn view_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    view: &'a crate::decl::ViewDecl,
) -> Result<(), E> {
    visit_child!(visitor, &view.name, Ident);
    visit_child!(visitor, &view.param_type, Type);
    visit_child!(visitor, &view.return_type, Type);

    // Visit constructors
    for constructor in &view.constructors {
        visit_child!(visitor, constructor, ViewConstructor);
    }
    Ok(())
}

/// Walk a view constructor.
///
/// Visits constructor name and result type.
/// Walk view declarations (alternative pattern interfaces, v2.0+ planned).
fn view_constructor_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    constructor: &'a crate::decl::ViewConstructor,
) -> Result<(), E> {
    visit_child!(visitor, &constructor.name, Ident);
    visit_child!(visitor, &constructor.result_type, Type);
    Ok(())
}

/// Walk a function parameter.
fn function_param_children<'a, E>(
    visitor: &mut impl FnMut(WorkItem<'a>) -> Result<(), E>,
    param: &'a FunctionParam,
) -> Result<(), E> {
    match &param.kind {
        FunctionParamKind::Regular {
            pattern,
            ty,
            default_value,
        } => {
            visit_child!(visitor, pattern, Pattern);
            visit_child!(visitor, ty, Type);
            if let Maybe::Some(default_expr) = default_value {
                visit_child!(visitor, default_expr, Expr);
            }
        }
        // Self parameters don't have children to visit
        FunctionParamKind::SelfValue
        | FunctionParamKind::SelfValueMut
        | FunctionParamKind::SelfRef
        | FunctionParamKind::SelfRefMut
        | FunctionParamKind::SelfRefChecked
        | FunctionParamKind::SelfRefCheckedMut
        | FunctionParamKind::SelfRefUnsafe
        | FunctionParamKind::SelfRefUnsafeMut
        | FunctionParamKind::SelfOwn
        | FunctionParamKind::SelfOwnMut => {}
    }
    Ok(())
}

// ============================================================================
// CONVENIENCE FUNCTIONS
// ============================================================================

/// Traverse an expression iteratively (stack-safe).
///
/// This is a convenience function that wraps callbacks in [`IterativeVisitor`]
/// and performs stack-safe traversal.
///
/// # Example
///
/// ```
/// use verum_ast::{Expr, Literal, Span};
/// use verum_ast::visitor::{IterativeCallbacks, traverse_expr_iteratively};
///
/// struct Literals(usize);
/// impl IterativeCallbacks for Literals {
///     fn enter_literal(&mut self, _: &Literal) { self.0 += 1; }
/// }
/// let root = Expr::literal(Literal::int(42, Span::dummy()));
/// assert_eq!(traverse_expr_iteratively(Literals(0), &root)?.0, 1);
/// # Ok::<(), verum_ast::visitor::VisitLimit>(())
/// ```
pub fn traverse_expr_iteratively<V: IterativeCallbacks>(
    visitor: V,
    expr: &Expr,
) -> Result<V, VisitLimit> {
    let mut iter = IterativeVisitor::new(visitor);
    iter.traverse_expr(expr)?;
    Ok(iter.into_inner())
}

/// Traverse a statement iteratively (stack-safe).
pub fn traverse_stmt_iteratively<V: IterativeCallbacks>(
    visitor: V,
    stmt: &Stmt,
) -> Result<V, VisitLimit> {
    let mut iter = IterativeVisitor::new(visitor);
    iter.traverse_stmt(stmt)?;
    Ok(iter.into_inner())
}

/// Traverse a block iteratively (stack-safe).
pub fn traverse_block_iteratively<V: IterativeCallbacks>(
    visitor: V,
    block: &Block,
) -> Result<V, VisitLimit> {
    let mut iter = IterativeVisitor::new(visitor);
    iter.traverse_block(block)?;
    Ok(iter.into_inner())
}

/// Traverse an item iteratively (stack-safe).
pub fn traverse_item_iteratively<V: IterativeCallbacks>(
    visitor: V,
    item: &Item,
) -> Result<V, VisitLimit> {
    let mut iter = IterativeVisitor::new(visitor);
    iter.traverse_item(item)?;
    Ok(iter.into_inner())
}
