//! Persistent per-module `.vadm` source-admission cache (T5639 / M2D).
//!
//! Caches the post-admission `verum_ast::Module` (after `ResolvedCommitState::commit`)
//! together with deterministic DFS-ordered sidecar tables for all four
//! `#[serde(skip)]` fields in `verum_ast`:
//! - `Expr.ref_kind`
//! - `Expr.check_eliminated`
//! - `Expr.resolved_call_target`
//! - `ProvidedValue.selected`
//!
//! Soundness invariants:
//! - Keyed by BLAKE3 over domain tag, compiler binary identity
//!   (`cache_identity::executable()`), stdlib identity (when loaded), owner
//!   module path, `FileId`, exact pre-admission `Module` bytes, cross-module
//!   `graph_interface_digest` (exports + span-insensitive interface fingerprints
//!   + body scope-cleanup/async effect flags), and all `SemanticAnalysisPhase`
//!   feature flags.
//! - Errors are NEVER cached; only zero-diagnostic admitted modules are stored.
//! - Every `.vadm` file is zstd-compressed, integrity-protected by a trailing
//!   32-byte BLAKE3 MAC, and written atomically via temp-file + rename.
//! - Sidecar restoration verifies exact DFS node count parity; any mismatch,
//!   corruption, or I/O error degrades cleanly to a cache miss.
//! - Disabled cleanly via `VERUM_NO_ADMISSION_CACHE=1`.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde::{Deserialize, Serialize};
use verum_ast::decl::{FunctionBody, ImplItemKind, ProtocolItem, ProtocolItemKind, TypeDeclBody};
use verum_ast::expr::{Block, ConditionKind, Expr, ExprKind, RecoverBody, ReferenceKind, ResolvedCallTarget};
use verum_ast::span::Span;
use verum_ast::stmt::{ContextMethodSelection, ContextProviderSelection, ProvidedValue, Stmt, StmtKind};
use verum_ast::visitor::{Visitor, walk_expr, walk_stmt};
use verum_ast::{Item, ItemKind, Module, Type};
use verum_common::{Heap, List, Text};
use verum_modules::ModuleRegistry;
use verum_types::TypeCheckMetrics;

const VADM_MAGIC: &[u8; 6] = b"VADM\x00\x02";
const VADM_DOMAIN: &[u8] = b"verum-vadm-v2";
static TEMP_NONCE: AtomicU64 = AtomicU64::new(0);

/// Feature and configuration fingerprint for `SemanticAnalysisPhase`.
#[derive(Debug, Clone)]
pub struct AdmissionPhaseFlags {
    pub target_triple_or_cfg: String,
    pub has_stdlib_metadata: bool,
    pub cubical_enabled: bool,
    pub dependent_enabled: bool,
    pub higher_kinded_enabled: bool,
    pub universe_poly_enabled: bool,
    pub coinductive_enabled: bool,
    pub quotient_enabled: bool,
    pub instance_search_enabled: bool,
    pub coherence_check_depth: u32,
    pub protocol_resolution_strategy: String,
    pub protocol_blanket_impls: bool,
    pub protocol_coherence_mode: String,
    pub protocol_higher_kinded_protocols: bool,
    pub protocol_generic_associated_types: bool,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
enum CachedRefKind {
    Managed,
    Checked,
    Unsafe,
}

impl From<ReferenceKind> for CachedRefKind {
    fn from(kind: ReferenceKind) -> Self {
        match kind {
            ReferenceKind::Managed => Self::Managed,
            ReferenceKind::Checked => Self::Checked,
            ReferenceKind::Unsafe => Self::Unsafe,
        }
    }
}

impl From<CachedRefKind> for ReferenceKind {
    fn from(kind: CachedRefKind) -> Self {
        match kind {
            CachedRefKind::Managed => Self::Managed,
            CachedRefKind::Checked => Self::Checked,
            CachedRefKind::Unsafe => Self::Unsafe,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
enum CachedCallTarget {
    ValueCopy,
    TensorBinary,
    StaticCall {
        qualified_name: Text,
        source_method: Option<(Text, Span)>,
        type_prefix_receiver: bool,
        resolver_pinned: bool,
    },
    VariantCtor {
        tag: u32,
        parent_type_name: Option<Text>,
    },
}

impl From<&ResolvedCallTarget> for CachedCallTarget {
    fn from(target: &ResolvedCallTarget) -> Self {
        match target {
            ResolvedCallTarget::ValueCopy => Self::ValueCopy,
            ResolvedCallTarget::TensorBinary => Self::TensorBinary,
            ResolvedCallTarget::StaticCall {
                qualified_name,
                source_method,
                type_prefix_receiver,
                resolver_pinned,
            } => Self::StaticCall {
                qualified_name: qualified_name.clone(),
                source_method: source_method.clone(),
                type_prefix_receiver: *type_prefix_receiver,
                resolver_pinned: *resolver_pinned,
            },
            ResolvedCallTarget::VariantCtor {
                tag,
                parent_type_name,
            } => Self::VariantCtor {
                tag: *tag,
                parent_type_name: parent_type_name.clone(),
            },
        }
    }
}

impl From<CachedCallTarget> for ResolvedCallTarget {
    fn from(target: CachedCallTarget) -> Self {
        match target {
            CachedCallTarget::ValueCopy => Self::ValueCopy,
            CachedCallTarget::TensorBinary => Self::TensorBinary,
            CachedCallTarget::StaticCall {
                qualified_name,
                source_method,
                type_prefix_receiver,
                resolver_pinned,
            } => Self::StaticCall {
                qualified_name,
                source_method,
                type_prefix_receiver,
                resolver_pinned,
            },
            CachedCallTarget::VariantCtor {
                tag,
                parent_type_name,
            } => Self::VariantCtor {
                tag,
                parent_type_name,
            },
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedExprMeta {
    ref_kind: Option<CachedRefKind>,
    check_eliminated: bool,
    resolved_call_target: Option<CachedCallTarget>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedContextMethodSelection {
    member: Text,
    owner: Text,
    span: Span,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedContextProviderSelection {
    context: Text,
    receiver: Type,
    methods: Vec<CachedContextMethodSelection>,
}

impl From<&ContextProviderSelection> for CachedContextProviderSelection {
    fn from(sel: &ContextProviderSelection) -> Self {
        Self {
            context: sel.context.clone(),
            receiver: sel.receiver.clone(),
            methods: sel
                .methods
                .iter()
                .map(|m| CachedContextMethodSelection {
                    member: m.member.clone(),
                    owner: m.owner.clone(),
                    span: m.span,
                })
                .collect(),
        }
    }
}

impl From<CachedContextProviderSelection> for ContextProviderSelection {
    fn from(sel: CachedContextProviderSelection) -> Self {
        let mut methods = List::with_capacity(sel.methods.len());
        for m in sel.methods {
            methods.push(ContextMethodSelection {
                member: m.member,
                owner: m.owner,
                span: m.span,
            });
        }
        Self {
            context: sel.context,
            receiver: sel.receiver,
            methods,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedMetrics {
    synth_count: usize,
    check_count: usize,
    unify_count: usize,
    time_us: u64,
    refinement_checks: usize,
    protocol_checks: usize,
    metadata_impl_index_entries: usize,
    metadata_impl_candidates: usize,
}

impl From<&TypeCheckMetrics> for CachedMetrics {
    fn from(m: &TypeCheckMetrics) -> Self {
        Self {
            synth_count: m.synth_count,
            check_count: m.check_count,
            unify_count: m.unify_count,
            time_us: m.time_us,
            refinement_checks: m.refinement_checks,
            protocol_checks: m.protocol_checks,
            metadata_impl_index_entries: m.metadata_impl_index_entries,
            metadata_impl_candidates: m.metadata_impl_candidates,
        }
    }
}

impl From<CachedMetrics> for TypeCheckMetrics {
    fn from(m: CachedMetrics) -> Self {
        Self {
            synth_count: m.synth_count,
            check_count: m.check_count,
            unify_count: m.unify_count,
            time_us: m.time_us,
            refinement_checks: m.refinement_checks,
            protocol_checks: m.protocol_checks,
            metadata_impl_index_entries: m.metadata_impl_index_entries,
            metadata_impl_candidates: m.metadata_impl_candidates,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedAdmissionEntry {
    module: Module,
    expr_count: usize,
    expr_sparse: Vec<(usize, CachedExprMeta)>,
    provide_count: usize,
    provide_sparse: Vec<(usize, CachedContextProviderSelection)>,
    metrics: CachedMetrics,
}

trait SidecarHandler {
    fn on_expr(&mut self, expr: &mut Expr);
    fn on_provide(&mut self, value: &mut ProvidedValue);
}

struct SidecarExtractor {
    expr_count: usize,
    expr_sparse: Vec<(usize, CachedExprMeta)>,
    provide_count: usize,
    provide_sparse: Vec<(usize, CachedContextProviderSelection)>,
}

impl SidecarExtractor {
    fn new() -> Self {
        Self {
            expr_count: 0,
            expr_sparse: Vec::new(),
            provide_count: 0,
            provide_sparse: Vec::new(),
        }
    }
}

impl SidecarHandler for SidecarExtractor {
    fn on_expr(&mut self, expr: &mut Expr) {
        let idx = self.expr_count;
        self.expr_count += 1;
        if expr.ref_kind.is_some() || expr.check_eliminated || expr.resolved_call_target.is_some() {
            self.expr_sparse.push((
                idx,
                CachedExprMeta {
                    ref_kind: expr.ref_kind.map(Into::into),
                    check_eliminated: expr.check_eliminated,
                    resolved_call_target: expr.resolved_call_target.as_ref().map(Into::into),
                },
            ));
        }
    }

    fn on_provide(&mut self, value: &mut ProvidedValue) {
        let idx = self.provide_count;
        self.provide_count += 1;
        if let Some(sel) = value.selected.as_deref() {
            self.provide_sparse.push((idx, sel.into()));
        }
    }
}

struct SidecarRestorer {
    expr_idx: usize,
    expr_sparse_pos: usize,
    expr_sparse: Vec<(usize, CachedExprMeta)>,
    provide_idx: usize,
    provide_sparse_pos: usize,
    provide_sparse: Vec<(usize, CachedContextProviderSelection)>,
}

impl SidecarRestorer {
    fn new(
        expr_sparse: Vec<(usize, CachedExprMeta)>,
        provide_sparse: Vec<(usize, CachedContextProviderSelection)>,
    ) -> Self {
        Self {
            expr_idx: 0,
            expr_sparse_pos: 0,
            expr_sparse,
            provide_idx: 0,
            provide_sparse_pos: 0,
            provide_sparse,
        }
    }
}

impl SidecarHandler for SidecarRestorer {
    fn on_expr(&mut self, expr: &mut Expr) {
        let idx = self.expr_idx;
        self.expr_idx += 1;
        if self
            .expr_sparse
            .get(self.expr_sparse_pos)
            .is_some_and(|(target, _)| *target == idx)
        {
            let meta = self.expr_sparse[self.expr_sparse_pos].1.clone();
            self.expr_sparse_pos += 1;
            expr.ref_kind = meta.ref_kind.map(Into::into);
            expr.check_eliminated = meta.check_eliminated;
            expr.resolved_call_target = meta.resolved_call_target.map(Into::into);
        } else {
            expr.ref_kind = None;
            expr.check_eliminated = false;
            expr.resolved_call_target = None;
        }
    }

    fn on_provide(&mut self, value: &mut ProvidedValue) {
        let idx = self.provide_idx;
        self.provide_idx += 1;
        if self
            .provide_sparse
            .get(self.provide_sparse_pos)
            .is_some_and(|(target, _)| *target == idx)
        {
            let sel = self.provide_sparse[self.provide_sparse_pos].1.clone();
            self.provide_sparse_pos += 1;
            value.selected = Some(Heap::new(sel.into()));
        } else {
            value.selected = None;
        }
    }
}

enum WalkNode<'a> {
    Item(&'a mut Item),
    Block(&'a mut Block),
    Expr(&'a mut Expr),
    Provide(&'a mut ProvidedValue),
}

fn push_function_body<'a>(body: &'a mut FunctionBody, stack: &mut Vec<WalkNode<'a>>) {
    match body {
        FunctionBody::Block(block) => stack.push(WalkNode::Block(block)),
        FunctionBody::Expr(expr) => stack.push(WalkNode::Expr(expr)),
    }
}

fn push_protocol_items<'a>(items: &'a mut [ProtocolItem], stack: &mut Vec<WalkNode<'a>>) {
    let mut children = Vec::new();
    for item in items.iter_mut() {
        if let ProtocolItemKind::Function { decl, default_impl } = &mut item.kind {
            if let Some(body) = &mut decl.body {
                push_function_body(body, &mut children);
            }
            if let Some(body) = default_impl {
                push_function_body(body, &mut children);
            }
        }
    }
    stack.extend(children.into_iter().rev());
}

fn push_recover_children<'a>(recover: &'a mut RecoverBody, children: &mut Vec<WalkNode<'a>>) {
    match recover {
        RecoverBody::MatchArms { arms, .. } => {
            for arm in arms.iter_mut() {
                if let Some(guard) = &mut arm.guard {
                    children.push(WalkNode::Expr(guard));
                }
                if let Some(with_clause) = &mut arm.with_clause {
                    for expr in with_clause.iter_mut() {
                        children.push(WalkNode::Expr(expr));
                    }
                }
                children.push(WalkNode::Expr(&mut arm.body));
            }
        }
        RecoverBody::Closure { body, .. } => {
            children.push(WalkNode::Expr(body));
        }
    }
}

/// Unified, iterative (zero stack amplification) DFS traversal shared identically
/// by sidecar extraction and restoration.
fn walk_module_sidecars(module: &mut Module, handler: &mut impl SidecarHandler) {
    let mut stack: Vec<WalkNode<'_>> = Vec::new();
    for item in module.items.iter_mut().rev() {
        stack.push(WalkNode::Item(item));
    }

    while let Some(node) = stack.pop() {
        match node {
            WalkNode::Item(item) => match &mut item.kind {
                ItemKind::Function(decl) => {
                    if let Some(body) = &mut decl.body {
                        push_function_body(body, &mut stack);
                    }
                }
                ItemKind::Module(mod_decl) => {
                    if let Some(items) = &mut mod_decl.items {
                        for sub in items.iter_mut().rev() {
                            stack.push(WalkNode::Item(sub));
                        }
                    }
                }
                ItemKind::Impl(impl_decl) => {
                    let mut children = Vec::new();
                    for impl_item in impl_decl.items.iter_mut() {
                        match &mut impl_item.kind {
                            ImplItemKind::Function(func) => {
                                if let Some(body) = &mut func.body {
                                    push_function_body(body, &mut children);
                                }
                            }
                            ImplItemKind::Const { value, .. } => {
                                children.push(WalkNode::Expr(value));
                            }
                            _ => {}
                        }
                    }
                    stack.extend(children.into_iter().rev());
                }
                ItemKind::Type(type_decl) => {
                    if let TypeDeclBody::Protocol(body) = &mut type_decl.body {
                        push_protocol_items(&mut body.items, &mut stack);
                    }
                }
                ItemKind::Protocol(proto_decl) => {
                    push_protocol_items(&mut proto_decl.items, &mut stack);
                }
                ItemKind::Const(const_decl) => {
                    stack.push(WalkNode::Expr(&mut const_decl.value));
                }
                ItemKind::Static(static_decl) => {
                    stack.push(WalkNode::Expr(&mut static_decl.value));
                }
                _ => {}
            },
            WalkNode::Block(block) => {
                let mut children = Vec::new();
                for stmt in block.stmts.iter_mut() {
                    match &mut stmt.kind {
                        StmtKind::Let { value, .. } => {
                            if let Some(v) = value {
                                children.push(WalkNode::Expr(v));
                            }
                        }
                        StmtKind::LetElse {
                            value, else_block, ..
                        } => {
                            children.push(WalkNode::Expr(value));
                            children.push(WalkNode::Block(else_block));
                        }
                        StmtKind::Expr { expr, .. } => children.push(WalkNode::Expr(expr)),
                        StmtKind::Defer(e) | StmtKind::Errdefer(e) => {
                            children.push(WalkNode::Expr(e));
                        }
                        StmtKind::Provide { value, .. } => {
                            children.push(WalkNode::Provide(value));
                        }
                        StmtKind::ProvideScope { value, block, .. } => {
                            children.push(WalkNode::Provide(value));
                            children.push(WalkNode::Expr(block));
                        }
                        StmtKind::Item(item) => children.push(WalkNode::Item(item)),
                        StmtKind::Empty => {}
                    }
                }
                if let Some(tail) = block.expr.as_deref_mut() {
                    children.push(WalkNode::Expr(tail));
                }
                stack.extend(children.into_iter().rev());
            }
            WalkNode::Provide(value) => {
                handler.on_provide(value);
                stack.push(WalkNode::Expr(&mut *value));
            }
            WalkNode::Expr(expr) => {
                handler.on_expr(expr);
                let mut children = Vec::new();
                let handles_blocks = matches!(
                    expr.kind,
                    ExprKind::Block(_)
                        | ExprKind::Async(_)
                        | ExprKind::Unsafe(_)
                        | ExprKind::Meta(_)
                        | ExprKind::If { .. }
                        | ExprKind::Loop { .. }
                        | ExprKind::While { .. }
                        | ExprKind::For { .. }
                        | ExprKind::ForAwait { .. }
                        | ExprKind::Nursery { .. }
                );
                if handles_blocks {
                    match &mut expr.kind {
                        ExprKind::Block(block)
                        | ExprKind::Async(block)
                        | ExprKind::Unsafe(block)
                        | ExprKind::Meta(block) => {
                            children.push(WalkNode::Block(block));
                        }
                        ExprKind::If {
                            condition,
                            then_branch,
                            else_branch,
                        } => {
                            for cond in condition.conditions.iter_mut() {
                                match cond {
                                    ConditionKind::Expr(inner) => {
                                        children.push(WalkNode::Expr(inner));
                                    }
                                    ConditionKind::Let { value, .. } => {
                                        children.push(WalkNode::Expr(value));
                                    }
                                }
                            }
                            children.push(WalkNode::Block(then_branch));
                            if let Some(else_branch) = else_branch {
                                children.push(WalkNode::Expr(else_branch));
                            }
                        }
                        ExprKind::Loop {
                            body, invariants, ..
                        } => {
                            children.push(WalkNode::Block(body));
                            for inv in invariants.iter_mut() {
                                children.push(WalkNode::Expr(inv));
                            }
                        }
                        ExprKind::While {
                            condition,
                            body,
                            invariants,
                            decreases,
                            ..
                        } => {
                            children.push(WalkNode::Expr(condition));
                            children.push(WalkNode::Block(body));
                            for clause in invariants.iter_mut().chain(decreases.iter_mut()) {
                                children.push(WalkNode::Expr(clause));
                            }
                        }
                        ExprKind::For {
                            iter,
                            body,
                            invariants,
                            decreases,
                            ..
                        } => {
                            children.push(WalkNode::Expr(iter));
                            children.push(WalkNode::Block(body));
                            for clause in invariants.iter_mut().chain(decreases.iter_mut()) {
                                children.push(WalkNode::Expr(clause));
                            }
                        }
                        ExprKind::ForAwait {
                            async_iterable,
                            body,
                            invariants,
                            decreases,
                            ..
                        } => {
                            children.push(WalkNode::Expr(async_iterable));
                            children.push(WalkNode::Block(body));
                            for clause in invariants.iter_mut().chain(decreases.iter_mut()) {
                                children.push(WalkNode::Expr(clause));
                            }
                        }
                        ExprKind::Nursery {
                            options,
                            body,
                            on_cancel,
                            recover,
                            ..
                        } => {
                            if let Some(timeout) = &mut options.timeout {
                                children.push(WalkNode::Expr(timeout));
                            }
                            if let Some(max_tasks) = &mut options.max_tasks {
                                children.push(WalkNode::Expr(max_tasks));
                            }
                            children.push(WalkNode::Block(body));
                            if let Some(on_cancel) = on_cancel {
                                children.push(WalkNode::Block(on_cancel));
                            }
                            if let Some(recover) = recover {
                                push_recover_children(recover, &mut children);
                            }
                        }
                        _ => unreachable!(),
                    }
                } else {
                    let mut nested_items = Vec::new();
                    verum_ast::visit_mut::each_child_expr_and_item_mut(
                        expr,
                        &mut |child| children.push(WalkNode::Expr(child)),
                        &mut |nested| nested_items.push(WalkNode::Item(nested)),
                    );
                    children.extend(nested_items);
                }
                stack.extend(children.into_iter().rev());
            }
        }
    }
}

/// Lightweight body-effect collector for cross-module soundness: tracks whether
/// a function body introduces scope cleanups (`defer`/`errdefer`/`provide`) or
/// async/concurrency constructs (`await`/`spawn`/`select`/`yield`) that can
/// influence callers' `source_callable_requirement` inference.
struct BodyEffectProbe {
    flags: u8,
}

impl BodyEffectProbe {
    const HAS_CLEANUP: u8 = 1 << 0;
    const HAS_ASYNC_OR_CONCUR: u8 = 1 << 1;

    fn probe_module(module: &Module) -> Vec<(String, u8)> {
        let mut out = Vec::new();
        Self::collect_items(&module.items, "", &mut out);
        out.sort_unstable();
        out
    }

    fn collect_items(items: &[verum_ast::Item], prefix: &str, out: &mut Vec<(String, u8)>) {
        for item in items {
            match &item.kind {
                ItemKind::Function(decl) => {
                    let mut probe = Self { flags: 0 };
                    probe.visit_function(decl);
                    let key = if prefix.is_empty() {
                        decl.name.as_str().to_owned()
                    } else {
                        format!("{prefix}::{}", decl.name.as_str())
                    };
                    out.push((key, probe.flags));
                }
                ItemKind::Impl(impl_decl) => {
                    for impl_item in &impl_decl.items {
                        if let verum_ast::decl::ImplItemKind::Function(decl) = &impl_item.kind {
                            let mut probe = Self { flags: 0 };
                            probe.visit_function(decl);
                            let key = format!("{prefix}#impl::{}", decl.name.as_str());
                            out.push((key, probe.flags));
                        }
                    }
                }
                ItemKind::Module(mod_decl) => {
                    if let Some(sub_items) = &mod_decl.items {
                        let next_prefix = if prefix.is_empty() {
                            mod_decl.name.as_str().to_owned()
                        } else {
                            format!("{prefix}::{}", mod_decl.name.as_str())
                        };
                        Self::collect_items(sub_items, &next_prefix, out);
                    }
                }
                _ => {}
            }
        }
    }
}

impl Visitor for BodyEffectProbe {
    fn visit_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Defer(_)
            | StmtKind::Errdefer(_)
            | StmtKind::Provide { .. }
            | StmtKind::ProvideScope { .. } => {
                self.flags |= Self::HAS_CLEANUP;
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Await(_)
            | ExprKind::Spawn { .. }
            | ExprKind::Select { .. }
            | ExprKind::Yield(_)
            | ExprKind::Async(_)
            | ExprKind::Nursery { .. } => {
                self.flags |= Self::HAS_ASYNC_OR_CONCUR;
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_bytes(h: &mut blake3::Hasher, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

fn hash_bool(h: &mut blake3::Hasher, b: bool) {
    h.update(&[u8::from(b)]);
}

fn hash_u32(h: &mut blake3::Hasher, v: u32) {
    h.update(&v.to_le_bytes());
}

fn hash_u64(h: &mut blake3::Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}

/// Compute a deterministic, body-edit-tolerant digest of the cross-module
/// declaration graph shared by all workers in `check_source_roster`.
pub fn compute_graph_interface_digest(registry: &ModuleRegistry) -> [u8; 32] {
    let mut modules: Vec<(String, &verum_modules::ModuleInfo)> = registry
        .all_modules()
        .map(|(_, info)| (info.path.to_string(), &**info))
        .collect();
    modules.sort_unstable_by(|a, b| a.0.cmp(&b.0));

    let mut h = blake3::Hasher::new();
    hash_bytes(&mut h, b"verum-vadm-graph-v1");
    hash_u64(&mut h, modules.len() as u64);
    for (path, info) in modules {
        hash_str(&mut h, &path);
        hash_u32(&mut h, info.file_id.raw());

        let mut exports: Vec<(String, String)> = info
            .exports
            .all_exports()
            .map(|(k, item)| {
                (
                    k.to_string(),
                    format!(
                        "{:?}:{:?}:{:?}:{:?}",
                        item.kind, item.visibility, item.source_module, item.original_name
                    ),
                )
            })
            .collect();
        exports.sort_unstable();
        hash_u64(&mut h, exports.len() as u64);
        for (name, desc) in exports {
            hash_str(&mut h, &name);
            hash_str(&mut h, &desc);
        }

        let iface_fp = verum_modules::module_interface_fingerprint(&info.ast);
        h.update(&iface_fp);

        let effects = BodyEffectProbe::probe_module(&info.ast);
        hash_u64(&mut h, effects.len() as u64);
        for (fn_key, flags) in effects {
            hash_str(&mut h, &fn_key);
            h.update(&[flags]);
        }
    }
    *h.finalize().as_bytes()
}

/// Compute the sound per-module `.vadm` cache key. Returns `None` when the
/// cache is disabled (`VERUM_NO_ADMISSION_CACHE`) or executable identity is
/// unavailable.
pub fn compute_admission_key(
    owner: &str,
    module: &Module,
    graph_interface_digest: &[u8; 32],
    flags: &AdmissionPhaseFlags,
) -> Option<blake3::Hash> {
    if std::env::var_os("VERUM_NO_ADMISSION_CACHE").is_some() {
        return None;
    }
    let compiler_id = crate::cache_identity::executable().ok()?;
    let ast_bytes = bincode::serialize(module).ok()?;

    let mut h = blake3::Hasher::new();
    hash_bytes(&mut h, VADM_DOMAIN);
    h.update(compiler_id.as_bytes());
    hash_bool(&mut h, flags.has_stdlib_metadata);
    if flags.has_stdlib_metadata {
        h.update(crate::embedded_stdlib_vbc::resolved_stdlib_identity().as_bytes());
    }
    hash_str(&mut h, owner);
    hash_u32(&mut h, module.file_id.raw());
    hash_bytes(&mut h, &ast_bytes);
    h.update(graph_interface_digest);

    hash_str(&mut h, &flags.target_triple_or_cfg);
    hash_bool(&mut h, flags.cubical_enabled);
    hash_bool(&mut h, flags.dependent_enabled);
    hash_bool(&mut h, flags.higher_kinded_enabled);
    hash_bool(&mut h, flags.universe_poly_enabled);
    hash_bool(&mut h, flags.coinductive_enabled);
    hash_bool(&mut h, flags.quotient_enabled);
    hash_bool(&mut h, flags.instance_search_enabled);
    hash_u32(&mut h, flags.coherence_check_depth);
    hash_str(&mut h, &flags.protocol_resolution_strategy);
    hash_bool(&mut h, flags.protocol_blanket_impls);
    hash_str(&mut h, &flags.protocol_coherence_mode);
    hash_bool(&mut h, flags.protocol_higher_kinded_protocols);
    hash_bool(&mut h, flags.protocol_generic_associated_types);

    Some(h.finalize())
}

fn cache_file_path(cache_dir: &Path, key: &blake3::Hash) -> PathBuf {
    cache_dir.join(format!("{}.vadm", key.to_hex()))
}

/// Load and integrity-verify a cached admitted `Module` and its metrics.
/// Returns `None` on miss, corruption, MAC mismatch, or sidecar cursor mismatch.
pub fn load_admitted_module(
    cache_dir: &Path,
    key: &blake3::Hash,
) -> Option<(Module, TypeCheckMetrics)> {
    let path = cache_file_path(cache_dir, key);
    let raw = std::fs::read(&path).ok()?;
    // Envelope: magic(6) + key(32) + comp_len(4) + comp_bytes + mac(32)
    if raw.len() < VADM_MAGIC.len() + 32 + 4 + 32 {
        return None;
    }
    let payload_end = raw.len() - 32;
    let expected_mac = blake3::hash(&raw[..payload_end]);
    if expected_mac.as_bytes() != &raw[payload_end..] {
        return None;
    }

    let mut pos = 0usize;
    if &raw[pos..pos + VADM_MAGIC.len()] != VADM_MAGIC {
        return None;
    }
    pos += VADM_MAGIC.len();

    if &raw[pos..pos + 32] != key.as_bytes() {
        return None;
    }
    pos += 32;

    let comp_len = u32::from_le_bytes(raw[pos..pos + 4].try_into().ok()?) as usize;
    pos += 4;
    if pos + comp_len != payload_end {
        return None;
    }

    let decompressed = verum_vbc::archive::decompress_data(&raw[pos..pos + comp_len]).ok()?;
    let mut entry: CachedAdmissionEntry = bincode::deserialize(&decompressed).ok()?;

    let mut restorer = SidecarRestorer::new(entry.expr_sparse, entry.provide_sparse);
    walk_module_sidecars(&mut entry.module, &mut restorer);
    if restorer.expr_idx != entry.expr_count
        || restorer.expr_sparse_pos != restorer.expr_sparse.len()
        || restorer.provide_idx != entry.provide_count
        || restorer.provide_sparse_pos != restorer.provide_sparse.len()
    {
        return None;
    }

    Some((entry.module, entry.metrics.into()))
}

/// Persist an admitted zero-error `Module` and its metrics atomically to `.vadm`.
/// All I/O errors degrade silently (cache is pure acceleration).
pub fn save_admitted_module(
    cache_dir: &Path,
    key: &blake3::Hash,
    module: &Module,
    metrics: &TypeCheckMetrics,
) {
    let mut cloned = module.clone();
    let mut extractor = SidecarExtractor::new();
    walk_module_sidecars(&mut cloned, &mut extractor);

    let entry = CachedAdmissionEntry {
        module: cloned,
        expr_count: extractor.expr_count,
        expr_sparse: extractor.expr_sparse,
        provide_count: extractor.provide_count,
        provide_sparse: extractor.provide_sparse,
        metrics: metrics.into(),
    };
    let Ok(raw_bytes) = bincode::serialize(&entry) else {
        return;
    };
    let Ok(compressed) = verum_vbc::archive::compress_data(
        &raw_bytes,
        verum_vbc::archive::DEFAULT_COMPRESSION_LEVEL,
    ) else {
        return;
    };
    let Ok(comp_len) = u32::try_from(compressed.len()) else {
        return;
    };

    let mut buf = Vec::with_capacity(VADM_MAGIC.len() + 32 + 4 + compressed.len() + 32);
    buf.extend_from_slice(VADM_MAGIC);
    buf.extend_from_slice(key.as_bytes());
    buf.extend_from_slice(&comp_len.to_le_bytes());
    buf.extend_from_slice(&compressed);
    let mac = blake3::hash(&buf);
    buf.extend_from_slice(mac.as_bytes());

    if std::fs::create_dir_all(cache_dir).is_ok() {
        let final_path = cache_file_path(cache_dir, key);
        let nonce = TEMP_NONCE.fetch_add(1, Ordering::Relaxed);
        let tmp_path = cache_dir.join(format!(
            ".{}.{}.{}.vadm.tmp",
            key.to_hex(),
            std::process::id(),
            nonce
        ));
        if std::fs::write(&tmp_path, &buf).is_ok() {
            if std::fs::rename(&tmp_path, &final_path).is_err() {
                let _ = std::fs::remove_file(&tmp_path);
            }
        }
    }
}
