//! Revision-bound projections of the language server's actual analysis.
//! Architecture consumers share AST identities with diagnostics/navigation;
//! a declaration graph is not a proof of runtime implementation correspondence.
use crate::{
    Backend, DocumentState, diagnostics::project_diagnostics, position_utils::ast_span_to_range,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tower_lsp::{
    jsonrpc,
    lsp_types::{Diagnostic, Range, TextDocumentIdentifier, Url},
};
use verum_ast::{ItemKind, Span, decl::TypeDeclBody, expr::{BinOp, ExprKind}, ty::PathSegment};
use verum_common::{List, Text};

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SnapshotParams {
    pub text_document: TextDocumentIdentifier,
    pub version: i32,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CheckSnapshotParams {
    pub text_document: TextDocumentIdentifier,
    #[serde(default)]
    pub version: Option<i32>,
    #[serde(default)]
    pub source: Option<String>,
    #[serde(default)]
    pub source_mode: Option<verum_common::source_mode::SourceMode>,
}

#[derive(Debug, Serialize)]
pub struct CheckSnapshot {
    pub schema: &'static str,
    pub uri: Url,
    pub version: i32,
    pub source_hash: Text,
    pub source_mode: verum_common::source_mode::SourceMode,
    pub parsed: bool,
    pub ok: bool,
    pub error_count: usize,
    pub warning_count: usize,
    pub elapsed_ms: u64,
    pub project_revision: Option<Text>,
    pub library_metadata: Option<crate::library_metadata::LibraryIdentity>,
    pub analysis_scope: &'static str,
    pub stdout: Text,
    pub stderr: Text,
    pub diagnostics: List<Diagnostic>,
    pub dependency_diagnostics: List<crate::diagnostics::DependencyDiagnostic>,
}

#[derive(Debug, Serialize)]
pub struct Declaration {
    pub id: Text,
    pub name: Text,
    pub kind: &'static str,
    pub type_display: Option<Text>,
    pub range: Range,
    pub selection_range: Range,
    pub requirements: List<Requirement>,
    pub preconditions: List<Requirement>,
    pub postconditions: List<Requirement>,
    pub architecture: List<ArchitectureAnnotation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub record_fields: Option<Vec<RecordMember>>,
}
#[derive(Debug, Serialize)]
pub struct RecordMember {
    pub name: Text,
    pub selection_range: Range,
    pub annotation: Requirement,
    /// Earlier field ordinals from the compiler. None means analysis could
    /// not establish the dependencies for this revision.
    pub depends_on: Option<Vec<usize>>,
}
#[derive(Debug, Serialize)]
pub struct Requirement {
    pub source: Text,
    pub range: Range,
}
#[derive(Debug, Serialize)]
pub struct ArchitectureArgument {
    pub name: Option<Text>,
    pub value: Requirement,
}
#[derive(Debug, Serialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum ArchitectureInterpretation {
    /// A parsed declaration, including kernel defaults. No body inference or
    /// architecture proof has been run by this projection.
    Declared { canonical: verum_kernel::arch::Shape },
    Invalid { message: Text },
}
#[derive(Debug, Serialize)]
pub struct ArchitectureAnnotation {
    pub attribute: Requirement,
    /// Preserve the actual supplied arguments separately from normalized
    /// values: defaulted fields are not claims made explicitly by the author.
    pub supplied: List<ArchitectureArgument>,
    #[serde(flatten)]
    pub interpretation: ArchitectureInterpretation,
}
#[derive(Debug, Serialize)]
pub struct MountSnapshot {
    #[serde(flatten)]
    pub declaration: Requirement,
    pub resolution: Option<crate::project_context::MountResolution>,
}
/// A lexical `provide Context = value` or `provide Context = value in { ... }` site
/// extracted for Context/DI topology visualization in Verum Studio (T5603).
#[derive(Debug, Clone, Serialize)]
pub struct ContextProvideSite {
    pub context: Text,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alias: Option<Text>,
    pub enclosing: Text,
    pub scoped: bool,
    pub source: Text,
    pub range: Range,
}
#[derive(Debug, Serialize)]
pub struct DocumentSnapshot {
    pub source_mode: verum_common::source_mode::SourceMode,
    pub schema: &'static str,
    pub uri: Url,
    pub version: i32,
    pub source_hash: Text,
    pub parsed: bool,
    pub project_revision: Option<Text>,
    pub library_metadata: Option<crate::library_metadata::LibraryIdentity>,
    pub bindings: List<crate::project_context::ProjectBinding>,
    pub analysis_scope: &'static str,
    pub diagnostics: List<Diagnostic>,
    pub dependency_diagnostics: List<crate::diagnostics::DependencyDiagnostic>,
    pub declarations: List<Declaration>,
    pub mounts: List<MountSnapshot>,
    #[serde(default, skip_serializing_if = "List::is_empty")]
    pub provides: List<ContextProvideSite>,
    /// None means parsing is unavailable; an empty list means no root attribute.
    pub architecture: Option<List<ArchitectureAnnotation>>,
}

fn requirement(doc: &DocumentState, span: Span) -> Requirement {
    Requirement {
        source: doc
            .text
            .get(span.start as usize..span.end as usize)
            .unwrap_or("")
            .into(),
        range: ast_span_to_range(&span, &doc.text),
    }
}

fn architecture_annotations(doc: &DocumentState, attributes: &[verum_ast::Attribute]) -> List<ArchitectureAnnotation> {
    attributes.iter().filter(|attribute| attribute.is_named("arch_module")).map(|attribute| {
        let args = attribute.args.as_ref().map(|args| args.as_slice()).unwrap_or(&[]);
        let supplied = args.iter().map(|argument| {
            // Project syntax from AST nodes, not from spelling searches in text.
            let (name, value) = match &argument.kind {
                ExprKind::NamedArg { name, value } => (Some(name.name.clone()), value.as_ref()),
                ExprKind::Binary { op: BinOp::Assign, left, right } => {
                    let name = match &left.kind {
                        ExprKind::Path(path) => match path.segments.as_slice() {
                            [PathSegment::Name(name)] => Some(name.name.clone()),
                            _ => None,
                        },
                        _ => None,
                    };
                    (name, right.as_ref())
                }
                _ => (None, argument),
            };
            ArchitectureArgument { name, value: requirement(doc, value.span) }
        }).collect();
        let interpretation = match verum_kernel::arch_parse::parse_arch_module(args) {
            Ok(canonical) => ArchitectureInterpretation::Declared { canonical },
            Err(error) => ArchitectureInterpretation::Invalid { message: error.human_message().into() },
        };
        ArchitectureAnnotation { attribute: requirement(doc, attribute.span), supplied, interpretation }
    }).collect()
}

fn declaration_heading(item: &verum_ast::Item) -> Option<(&verum_ast::Ident, &'static str)> {
    Some(match &item.kind {
        ItemKind::Function(decl) => (&decl.name, "function"),
        ItemKind::Type(decl) => (
            &decl.name,
            match &decl.body {
                TypeDeclBody::Protocol(body) if body.is_context => "context",
                TypeDeclBody::Protocol(_) => "protocol",
                TypeDeclBody::Record(_) => "record",
                TypeDeclBody::Variant(_) => "variant",
                _ => "type",
            },
        ),
        ItemKind::Context(decl) => (&decl.name, "context"),
        ItemKind::Protocol(decl) => (&decl.name, "protocol"),
        ItemKind::Const(decl) => (&decl.name, "constant"),
        ItemKind::Theorem(decl) => (&decl.name, "theorem"),
        ItemKind::Lemma(decl) => (&decl.name, "lemma"),
        ItemKind::Corollary(decl) => (&decl.name, "corollary"),
        ItemKind::Axiom(decl) => (&decl.name, "axiom"),
        ItemKind::Module(decl) => (&decl.name, "module"),
        _ => return None,
    })
}

fn declaration_id(uri: &Url, item: &verum_ast::Item, kind: &str) -> String {
    declaration_id_for_span(uri, item.span, kind)
}

fn declaration_id_for_span(uri: &Url, span: Span, kind: &str) -> String {
    format!("{}#{}:{}:{}", uri, span.start, span.end, kind)
}

/// Project member declarations (methods, associated constants, associated types)
/// inside an `implement` block so Studio's workspace/document index sees them.
fn project_impl_declarations(
    uri: &Url,
    doc: &DocumentState,
    impl_decl: &verum_ast::decl::ImplDecl,
) -> List<(Declaration, Span)> {
    use verum_ast::decl::ImplItemKind;
    let Some((owner_type, protocol_name)) = crate::document::extract_impl_target_name(&impl_decl.kind) else {
        return List::new();
    };
    let mut out = List::new();
    for impl_item in &impl_decl.items {
        match &impl_item.kind {
            ImplItemKind::Function(func) => {
                let qualified_name = format!("{}.{}", owner_type, func.name.as_str());
                let kind = "method";
                let requirements = func
                    .contexts
                    .iter()
                    .map(|context| requirement(doc, context.span))
                    .collect();
                let preconditions = func
                    .requires
                    .iter()
                    .map(|expr| requirement(doc, expr.span))
                    .collect();
                let postconditions = func
                    .ensures
                    .iter()
                    .map(|expr| requirement(doc, expr.span))
                    .collect();
                let mut architecture = architecture_annotations(doc, &impl_item.attributes);
                architecture.extend(architecture_annotations(doc, &func.attributes));
                let type_display = doc
                    .get_symbol(&qualified_name)
                    .and_then(|symbol| symbol.ty.as_ref())
                    .map(|ty| ty.to_string())
                    .or_else(|| {
                        let sig = crate::ast_format::format_function_signature(func);
                        Some(match &protocol_name {
                            Some(proto) => format!("{sig}  /* implement {proto} for {owner_type} */"),
                            None => sig,
                        })
                    })
                    .map(Text::from);
                out.push((
                    Declaration {
                        id: declaration_id_for_span(uri, impl_item.span, kind).into(),
                        name: qualified_name.into(),
                        kind,
                        type_display,
                        range: ast_span_to_range(&impl_item.span, &doc.text),
                        selection_range: ast_span_to_range(&func.name.span, &doc.text),
                        requirements,
                        preconditions,
                        postconditions,
                        architecture,
                        record_fields: None,
                    },
                    impl_item.span,
                ));
            }
            ImplItemKind::Const { name, ty, .. } => {
                let qualified_name = format!("{}.{}", owner_type, name.as_str());
                let kind = "constant";
                out.push((
                    Declaration {
                        id: declaration_id_for_span(uri, impl_item.span, kind).into(),
                        name: qualified_name.into(),
                        kind,
                        type_display: Some(crate::ast_format::format_type(ty).into()),
                        range: ast_span_to_range(&impl_item.span, &doc.text),
                        selection_range: ast_span_to_range(&name.span, &doc.text),
                        requirements: List::new(),
                        preconditions: List::new(),
                        postconditions: List::new(),
                        architecture: architecture_annotations(doc, &impl_item.attributes),
                        record_fields: None,
                    },
                    impl_item.span,
                ));
            }
            ImplItemKind::Type { name, ty, .. } => {
                let qualified_name = format!("{}.{}", owner_type, name.as_str());
                let kind = "type";
                out.push((
                    Declaration {
                        id: declaration_id_for_span(uri, impl_item.span, kind).into(),
                        name: qualified_name.into(),
                        kind,
                        type_display: Some(crate::ast_format::format_type(ty).into()),
                        range: ast_span_to_range(&impl_item.span, &doc.text),
                        selection_range: ast_span_to_range(&name.span, &doc.text),
                        requirements: List::new(),
                        preconditions: List::new(),
                        postconditions: List::new(),
                        architecture: architecture_annotations(doc, &impl_item.attributes),
                        record_fields: None,
                    },
                    impl_item.span,
                ));
            }
            _ => {}
        }
    }
    out
}

fn analysis_scope(doc: &DocumentState) -> &'static str {
    match (&doc.analysis_revision, &doc.library_metadata) {
        (Some(_), Some(_)) => "project-sources-with-library-metadata",
        (Some(_), None) => "project-sources-with-builtins",
        (None, _) => "single-module-with-builtins",
    }
}

fn project_declaration(
    uri: &Url,
    doc: &DocumentState,
    item: &verum_ast::Item,
    (name, kind): (&verum_ast::Ident, &'static str),
    semantic_fields_available: bool,
) -> Declaration {
    let requirement = |span| requirement(doc, span);
    let requirements = match &item.kind {
        ItemKind::Function(decl) => decl
            .contexts
            .iter()
            .map(|context| requirement(context.span))
            .collect(),
        _ => List::new(),
    };
    let (preconditions, postconditions) = match &item.kind {
        ItemKind::Function(decl) => (
            decl.requires
                .iter()
                .map(|expr| requirement(expr.span))
                .collect(),
            decl.ensures
                .iter()
                .map(|expr| requirement(expr.span))
                .collect(),
        ),
        ItemKind::Theorem(decl) | ItemKind::Lemma(decl) | ItemKind::Corollary(decl) => (
            decl.requires
                .iter()
                .map(|expr| requirement(expr.span))
                .collect(),
            decl.ensures
                .iter()
                .map(|expr| requirement(expr.span))
                .collect(),
        ),
        _ => (List::new(), List::new()),
    };
    let record_fields = match &item.kind {
        ItemKind::Type(decl) => match &decl.body {
            TypeDeclBody::Record(fields) => Some(
                fields
                    .iter()
                    .map(|field| {
                        let depends_on = doc
                            .get_symbol(&format!("{}.{}", name, field.name))
                            .filter(|symbol| {
                                symbol.def_span == field.span && semantic_fields_available
                            })
                            .and_then(|symbol| symbol.ty.as_ref())
                            .map(|ty| {
                                let mut slots: Vec<_> = ty
                                    .record_field_slots()
                                    .into_iter()
                                    .map(|slot| slot.ordinal)
                                    .collect();
                                slots.sort_unstable();
                                slots.dedup();
                                slots
                            });
                        RecordMember {
                            name: field.name.name.clone(),
                            selection_range: ast_span_to_range(&field.name.span, &doc.text),
                            annotation: requirement(field.ty.span),
                            depends_on,
                        }
                    })
                    .collect(),
            ),
            _ => None,
        },
        _ => None,
    };
    Declaration {
        id: declaration_id(uri, item, kind).into(),
        name: name.as_str().into(),
        kind,
        type_display: doc
            .get_symbol(name.as_str())
            .and_then(|symbol| symbol.ty.as_ref())
            .map(|ty| ty.to_string().into()),
        range: ast_span_to_range(&item.span, &doc.text),
        selection_range: ast_span_to_range(&name.span, &doc.text),
        requirements,
        preconditions,
        postconditions,
        architecture: architecture_annotations(doc, &item.attributes),
        record_fields,
    }
}

fn collect_context_provides(doc: &DocumentState, module: &verum_ast::Module) -> List<ContextProvideSite> {
    use verum_ast::{
        decl::{FunctionBody, ImplItemKind},
        expr::Block,
        stmt::StmtKind,
    };

    const MAX_PROVIDES: usize = 256;
    const MAX_WORK: usize = 8192;

    enum Work<'a> {
        Items(&'a [verum_ast::Item], Text),
        Block(&'a Block, Text),
        Expr(&'a verum_ast::Expr, Text),
    }

    let mut out = List::new();
    let mut stack = List::new();
    stack.push(Work::Items(&module.items, Text::new()));
    let mut steps = 0usize;

    while let Some(node) = stack.pop() {
        if out.len() >= MAX_PROVIDES || steps >= MAX_WORK {
            break;
        }
        steps += 1;
        match node {
            Work::Items(items, prefix) => {
                for item in items.iter().rev() {
                    match &item.kind {
                        ItemKind::Function(func) => {
                            let label: Text = if prefix.is_empty() {
                                func.name.name.clone()
                            } else {
                                format!("{prefix}.{}", func.name.name).into()
                            };
                            if let Some(body) = func.body.as_ref() {
                                match body {
                                    FunctionBody::Block(block) => stack.push(Work::Block(block, label)),
                                    FunctionBody::Expr(expr) => stack.push(Work::Expr(expr, label)),
                                }
                            }
                        }
                        ItemKind::Impl(imp) => {
                            for sub in imp.items.iter().rev() {
                                if let ImplItemKind::Function(func) = &sub.kind
                                    && let Some(body) = func.body.as_ref()
                                {
                                    let label: Text = if prefix.is_empty() {
                                        func.name.name.clone()
                                    } else {
                                        format!("{prefix}.{}", func.name.name).into()
                                    };
                                    match body {
                                        FunctionBody::Block(block) => stack.push(Work::Block(block, label)),
                                        FunctionBody::Expr(expr) => stack.push(Work::Expr(expr, label)),
                                    }
                                }
                            }
                        }
                        ItemKind::Module(sub) => {
                            if let Some(sub_items) = sub.items.as_ref() {
                                let next_prefix: Text = if prefix.is_empty() {
                                    sub.name.name.clone()
                                } else {
                                    format!("{prefix}.{}", sub.name.name).into()
                                };
                                stack.push(Work::Items(sub_items, next_prefix));
                            }
                        }
                        _ => {}
                    }
                }
            }
            Work::Block(block, enclosing) => {
                if let Some(expr) = block.expr.as_ref() {
                    stack.push(Work::Expr(expr, enclosing.clone()));
                }
                for stmt in block.stmts.iter().rev() {
                    match &stmt.kind {
                        StmtKind::Provide { context, alias, value } => {
                            if out.len() < MAX_PROVIDES {
                                out.push(ContextProvideSite {
                                    context: context.clone(),
                                    alias: alias.as_ref().cloned(),
                                    enclosing: enclosing.clone(),
                                    scoped: false,
                                    source: doc
                                        .text
                                        .get(stmt.span.start as usize..stmt.span.end as usize)
                                        .unwrap_or("")
                                        .lines()
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                        .into(),
                                    range: ast_span_to_range(&stmt.span, &doc.text),
                                });
                            }
                            stack.push(Work::Expr(value, enclosing.clone()));
                        }
                        StmtKind::ProvideScope { context, alias, value, block: scoped_expr } => {
                            if out.len() < MAX_PROVIDES {
                                out.push(ContextProvideSite {
                                    context: context.clone(),
                                    alias: alias.as_ref().cloned(),
                                    enclosing: enclosing.clone(),
                                    scoped: true,
                                    source: doc
                                        .text
                                        .get(stmt.span.start as usize..stmt.span.end as usize)
                                        .unwrap_or("")
                                        .lines()
                                        .next()
                                        .unwrap_or("")
                                        .trim()
                                        .into(),
                                    range: ast_span_to_range(&stmt.span, &doc.text),
                                });
                            }
                            stack.push(Work::Expr(scoped_expr, enclosing.clone()));
                            stack.push(Work::Expr(value, enclosing.clone()));
                        }
                        StmtKind::Expr { expr, .. } => {
                            stack.push(Work::Expr(expr, enclosing.clone()));
                        }
                        StmtKind::Let { value: Some(expr), .. } => {
                            stack.push(Work::Expr(expr, enclosing.clone()));
                        }
                        StmtKind::LetElse { value, else_block, .. } => {
                            stack.push(Work::Block(else_block, enclosing.clone()));
                            stack.push(Work::Expr(value, enclosing.clone()));
                        }
                        StmtKind::Defer(expr) | StmtKind::Errdefer(expr) => {
                            stack.push(Work::Expr(expr, enclosing.clone()));
                        }
                        StmtKind::Item(nested) => {
                            stack.push(Work::Items(std::slice::from_ref(nested), enclosing.clone()));
                        }
                        _ => {}
                    }
                }
            }
            Work::Expr(expr, enclosing) => match &expr.kind {
                ExprKind::Block(block)
                | ExprKind::Async(block)
                | ExprKind::Unsafe(block)
                | ExprKind::Meta(block) => {
                    stack.push(Work::Block(block, enclosing));
                }
                ExprKind::Try(inner) => {
                    stack.push(Work::Expr(inner, enclosing));
                }
                ExprKind::If { then_branch, else_branch, .. } => {
                    if let Some(el) = else_branch.as_ref() {
                        stack.push(Work::Expr(el, enclosing.clone()));
                    }
                    stack.push(Work::Block(then_branch, enclosing));
                }
                ExprKind::Match { expr: scrut, arms } => {
                    for arm in arms.iter().rev() {
                        stack.push(Work::Expr(&arm.body, enclosing.clone()));
                    }
                    stack.push(Work::Expr(scrut, enclosing));
                }
                ExprKind::Loop { body, .. }
                | ExprKind::While { body, .. }
                | ExprKind::For { body, .. }
                | ExprKind::ForAwait { body, .. } => {
                    stack.push(Work::Block(body, enclosing));
                }
                ExprKind::Closure { body, .. } => {
                    stack.push(Work::Expr(body, enclosing));
                }
                ExprKind::Spawn { expr: inner, .. } | ExprKind::Paren(inner) | ExprKind::Await(inner) => {
                    stack.push(Work::Expr(inner, enclosing));
                }
                ExprKind::Nursery { body, .. } => {
                    stack.push(Work::Block(body, enclosing));
                }
                _ => {}
            },
        }
    }
    out
}

impl DocumentSnapshot {
    pub fn from_document(uri: &Url, doc: &DocumentState) -> Self {
        let mut declarations = List::new();
        let mut mounts = List::new();
        let mut provides = List::new();
        let semantic_fields_available = !doc.diagnostics.iter().any(|d| d.is_error());
        if let Some(module) = &doc.module {
            provides = collect_context_provides(doc, module);
            for item in &module.items {
                if let Some(heading) = declaration_heading(item) {
                    declarations.push(project_declaration(
                        uri,
                        doc,
                        item,
                        heading,
                        semantic_fields_available,
                    ));
                } else if let ItemKind::Impl(impl_decl) = &item.kind {
                    for (decl, _span) in project_impl_declarations(uri, doc, impl_decl) {
                        declarations.push(decl);
                    }
                } else if matches!(item.kind, ItemKind::Mount(_)) {
                    mounts.push(MountSnapshot {
                        declaration: requirement(doc, item.span),
                        resolution: doc.mount_resolutions.get(&item.span.start).cloned(),
                    });
                }
            }
        }
        let (diagnostics, dependency_diagnostics) = project_diagnostics(
            &doc.diagnostics, &doc.text, uri, &doc.diagnostic_sources,
        );
        Self {
            schema: "verum-document-analysis/1",
            uri: uri.clone(),
            version: doc.version,
            source_hash: hex::encode(Sha256::digest(doc.text.as_bytes())).into(),
            source_mode: doc.source_mode,
            parsed: doc.module.is_some(),
            project_revision: doc.analysis_revision.clone(),
            library_metadata: doc.library_metadata.clone(),
            bindings: doc.project_bindings.clone(),
            analysis_scope: analysis_scope(doc),
            diagnostics,
            dependency_diagnostics,
            declarations,
            mounts,
            provides,
            architecture: doc.module.as_ref().map(|module| architecture_annotations(doc, &module.attributes)),
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct EvidenceParams {
    #[serde(flatten)]
    pub snapshot: SnapshotParams,
    pub expected_source_hash: String,
    pub expected_project_revision: Option<String>,
    pub declaration_id: Option<String>,
}

/// Project only the requested declaration; the full snapshot has a separate transport budget.
fn document_evidence(
    params: &EvidenceParams,
    doc: &DocumentState,
) -> jsonrpc::Result<serde_json::Value> {
    let uri = &params.snapshot.text_document.uri;
    let hash = hex::encode(Sha256::digest(doc.text.as_bytes()));
    if doc.version != params.snapshot.version
        || !params.expected_source_hash.eq_ignore_ascii_case(&hash)
        || params
            .expected_project_revision
            .as_deref()
            .is_some_and(|pin| Some(pin) != doc.analysis_revision.as_deref())
    {
        return Err(jsonrpc::Error::content_modified());
    }
    let errors = doc.diagnostics.iter().filter(|d| d.is_error()).count();
    let selected = params.declaration_id.as_ref().map(|id| -> jsonrpc::Result<_> {
        // The suffix encodes the UTF-8 extent and kind. Check the complete opaque ID,
        // including its URI, on the candidate before returning any declaration.
        let start = id.strip_prefix(uri.as_str()).and_then(|s| s.strip_prefix('#'))
            .and_then(|suffix| suffix.split_once(':')).and_then(|(start, _)| start.parse::<u32>().ok());
        let top_level = doc.module.iter().flat_map(|m| &m.items)
            .filter(|item| Some(item.span.start) == start)
            .filter_map(|item| Some((item, declaration_heading(item)?)))
            .find(|(item, (_, kind))| declaration_id(uri, item, kind) == *id)
            .map(|(item, heading)| (project_declaration(uri, doc, item, heading, errors == 0), item.span));
        let found = top_level.or_else(|| {
            doc.module.iter().flat_map(|m| &m.items).find_map(|item| {
                let ItemKind::Impl(impl_decl) = &item.kind else {
                    return None;
                };
                project_impl_declarations(uri, doc, impl_decl)
                    .into_iter()
                    .find(|(decl, span)| Some(span.start) == start && decl.id.as_str() == id.as_str())
            })
        });
        let (decl, span) = found
            .ok_or_else(|| jsonrpc::Error::invalid_params("Unknown declaration in this revision"))?;
        let bytes = doc.text.get(span.start as usize..span.end as usize).ok_or_else(jsonrpc::Error::internal_error)?;
        Ok((decl,
            serde_json::json!({"start":span.start,"end":span.end,"sha256":hex::encode(Sha256::digest(bytes.as_bytes()))})))
    }).transpose()?;
    let (declaration, extent) = selected.unzip();
    Ok(serde_json::json!({
        "schema":"verum-document-evidence/1", "uri":uri, "source_hash":hash, "source_mode":doc.source_mode, "version":doc.version,
        "project_revision":doc.analysis_revision, "library_metadata":doc.library_metadata, "analysis_scope":analysis_scope(doc),
        "parsed":doc.module.is_some(), "document_diagnostics":{"total":doc.diagnostics.len(),"errors":errors},
        "declaration":declaration, "declaration_span":extent,
        "architecture":doc.module.as_ref().map(|module| architecture_annotations(doc, &module.attributes))
    }))
}

fn display_path_for_uri(uri: &Url) -> String {
    uri.to_file_path()
        .ok()
        .map(|path| path.to_string_lossy().into_owned())
        .unwrap_or_else(|| uri.to_string())
}

fn remap_span_file(
    raw: &str,
    default_path: &str,
    uri_to_path: &verum_common::Map<Text, Text>,
) -> verum_common::Text {
    if raw.is_empty() {
        return verum_common::Text::from(default_path);
    }
    if let Some(mapped) = uri_to_path.get_borrowed(raw) {
        return mapped.clone();
    }
    if raw.starts_with("file://")
        && let Ok(parsed) = Url::parse(raw)
        && let Ok(path) = parsed.to_file_path()
    {
        return verum_common::Text::from(path.to_string_lossy().as_ref());
    }
    verum_common::Text::from(raw)
}

fn remap_diagnostic_for_render(
    diag: &verum_diagnostics::Diagnostic,
    default_path: &str,
    uri_to_path: &verum_common::Map<Text, Text>,
) -> verum_diagnostics::Diagnostic {
    let mut builder = verum_diagnostics::DiagnosticBuilder::new(diag.severity())
        .message(diag.message());
    if let Some(code) = diag.code() {
        builder = builder.code(code);
    }
    for label in diag.primary_labels() {
        let mut span = label.span.clone();
        span.file = remap_span_file(span.file.as_str(), default_path, uri_to_path);
        builder = builder.span_label(span, label.message.clone());
    }
    for label in diag.secondary_labels() {
        let mut span = label.span.clone();
        span.file = remap_span_file(span.file.as_str(), default_path, uri_to_path);
        builder = builder.secondary_span(span, label.message.clone());
    }
    for note in diag.notes() {
        builder = builder.add_note(note.message.clone());
    }
    for help in diag.helps() {
        builder = builder.help(help.message.clone());
    }
    for child in diag.children() {
        builder = builder.child(remap_diagnostic_for_render(child, default_path, uri_to_path));
    }
    if let Some(url) = diag.doc_url() {
        builder = builder.doc_url(url);
    }
    for fix in diag.suggested_fixes() {
        builder = builder.suggested_fix(fix.clone());
    }
    builder.build()
}

fn render_check_stderr(uri: &Url, doc: &DocumentState) -> Text {
    if doc.diagnostics.is_empty() {
        return Text::new();
    }
    let primary_path = display_path_for_uri(uri);
    let mut uri_to_path: verum_common::Map<Text, Text> = verum_common::Map::new();
    uri_to_path.insert(Text::from(uri.as_str()), Text::from(primary_path.as_str()));
    let mut emitter = verum_diagnostics::Emitter::new(verum_diagnostics::EmitterConfig::no_color());
    emitter.set_source_snapshot(&primary_path, verum_common::Maybe::Some(doc.text.as_str()));
    for source in doc.diagnostic_sources.values() {
        let fs_path = display_path_for_uri(&source.uri);
        uri_to_path.insert(Text::from(source.uri.as_str()), Text::from(fs_path.as_str()));
        emitter.set_source_snapshot(&fs_path, verum_common::Maybe::Some(source.text.as_str()));
    }
    let mut rendered: Vec<u8> = Vec::new();
    for diag in &doc.diagnostics {
        let remapped = remap_diagnostic_for_render(diag, &primary_path, &uri_to_path);
        let _ = emitter.emit(&remapped, &mut rendered);
    }
    Text::from(String::from_utf8_lossy(&rendered).into_owned())
}

impl CheckSnapshot {
    fn from_document(uri: &Url, doc: &DocumentState, elapsed: std::time::Duration) -> Self {
        let error_count = doc.diagnostics.iter().filter(|d| d.is_error()).count();
        let warning_count = doc.diagnostics.iter().filter(|d| d.is_warning()).count();
        let parsed = doc.module.is_some();
        let ok = parsed && error_count == 0;
        let elapsed_ms = elapsed.as_millis() as u64;
        let display_path = display_path_for_uri(uri);
        let stdout = if ok {
            Text::from(format!(
                "Checking {display_path}\n  ✓ checking {display_path} in {elapsed_ms}ms ({warning_count} warnings)\n"
            ))
        } else {
            Text::new()
        };
        let stderr = render_check_stderr(uri, doc);
        let (diagnostics, dependency_diagnostics) = project_diagnostics(
            &doc.diagnostics,
            &doc.text,
            uri,
            &doc.diagnostic_sources,
        );
        Self {
            schema: "verum-check-snapshot/1",
            uri: uri.clone(),
            version: doc.version,
            source_hash: hex::encode(Sha256::digest(doc.text.as_bytes())).into(),
            source_mode: doc.source_mode,
            parsed,
            ok,
            error_count,
            warning_count,
            elapsed_ms,
            project_revision: doc.analysis_revision.clone(),
            library_metadata: doc.library_metadata.clone(),
            analysis_scope: analysis_scope(doc),
            stdout,
            stderr,
            diagnostics,
            dependency_diagnostics,
        }
    }
}

struct TransientDocumentRestoreGuard<'a> {
    documents: &'a crate::document::DocumentStore,
    uri: Option<Url>,
    previous: Option<DocumentState>,
}

impl<'a> TransientDocumentRestoreGuard<'a> {
    fn install(
        documents: &'a crate::document::DocumentStore,
        uri: Url,
        transient: DocumentState,
    ) -> Self {
        let previous = documents.swap_document(uri.clone(), Some(transient));
        Self {
            documents,
            uri: Some(uri),
            previous,
        }
    }
}

impl Drop for TransientDocumentRestoreGuard<'_> {
    fn drop(&mut self) {
        if let Some(uri) = self.uri.take() {
            let _ = self.documents.swap_document(uri, self.previous.take());
        }
    }
}

impl Backend {
    pub async fn handle_check_snapshot(
        &self,
        params: CheckSnapshotParams,
    ) -> jsonrpc::Result<serde_json::Value> {
        let _guard = self.project_gate.lock().await;
        let started = std::time::Instant::now();
        let uri = params.text_document.uri;
        let requested_mode = params.source_mode.unwrap_or_default();

        // Warm fast-path: reuse the already-open document buffer without
        // re-parsing when no alternate source was supplied or the supplied
        // text + mode already match the open buffer.
        let use_warm_open = match &params.source {
            None => true,
            Some(src) => self
                .documents
                .with_document(&uri, |doc| doc.text == *src && doc.source_mode == requested_mode)
                .unwrap_or(false),
        };

        if use_warm_open {
            self.refresh_project_checked()?;
            return self
                .documents
                .with_document(&uri, |doc| {
                    if let Some(expected_version) = params.version
                        && doc.version != expected_version
                    {
                        return Err(jsonrpc::Error::content_modified());
                    }
                    serde_json::to_value(CheckSnapshot::from_document(&uri, doc, started.elapsed()))
                        .map_err(|_| jsonrpc::Error::internal_error())
                })
                .unwrap_or_else(|| Err(jsonrpc::Error::invalid_params("Document is not open")));
        }

        // Transient overlay path: check an unopened file or alternate draft
        // (e.g. agent proposal) while guaranteeing the previous open buffer is
        // restored on return, cancellation, or unwind.
        let src = params.source.expect("transient branch requires source");
        let file_id = self.documents.get_file_id(&uri);
        let transient = if self.uri_in_active_project(&uri) {
            DocumentState::with_source_mode_parsed_only(src, 1, file_id, requested_mode)
        } else {
            DocumentState::with_source_mode(src, 1, file_id, requested_mode)
        };
        let _restore = TransientDocumentRestoreGuard::install(&self.documents, uri.clone(), transient);
        self.refresh_project_checked()?;
        let snapshot = self
            .documents
            .with_document(&uri, |doc| {
                serde_json::to_value(CheckSnapshot::from_document(&uri, doc, started.elapsed()))
                    .map_err(|_| jsonrpc::Error::internal_error())
            })
            .unwrap_or_else(|| Err(jsonrpc::Error::internal_error()));
        drop(_restore);
        snapshot
    }

    pub async fn handle_document_evidence(
        &self,
        params: EvidenceParams,
    ) -> jsonrpc::Result<serde_json::Value> {
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        self.documents
            .with_document(&params.snapshot.text_document.uri, |doc| {
                document_evidence(&params, doc)
            })
            .unwrap_or_else(|| Err(jsonrpc::Error::invalid_params("Document is not open")))
    }
    pub async fn handle_project_snapshot(
        &self,
        _: serde_json::Value,
    ) -> jsonrpc::Result<serde_json::Value> {
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        let mut project = self.project.lock();
        let mut documents = self.documents.flat_collect_from_documents(|uri, doc| {
            vec![DocumentSnapshot::from_document(uri, doc)]
        });
        documents.sort_by(|left, right| left.uri.cmp(&right.uri));
        let topology = serde_json::to_value(project.import_topology()
            .map_err(|error| jsonrpc::Error::invalid_params(error.to_string()))?)
            .map_err(|_| jsonrpc::Error::internal_error())?;
        let mut snapshot = serde_json::json!({
            "schema": "verum-project-analysis/1",
            "coverage": "open-documents-and-source-dependencies",
            "project_revision": project.revision(),
            "library_metadata": project.library_identity(),
            "sources": project.identities,
            "issues": project.issues,
            "documents": documents,
        });
        snapshot["import_topology"] = topology;
        Ok(snapshot)
    }
    pub async fn handle_document_snapshot(
        &self,
        params: SnapshotParams,
    ) -> jsonrpc::Result<serde_json::Value> {
        let _guard = self.project_gate.lock().await;
        self.refresh_project();
        self.documents
            .with_document(&params.text_document.uri, |doc| {
                if doc.version != params.version {
                    return Err(jsonrpc::Error::content_modified());
                }
                serde_json::to_value(DocumentSnapshot::from_document(
                    &params.text_document.uri,
                    doc,
                ))
                .map_err(|_| jsonrpc::Error::internal_error())
            })
            .unwrap_or_else(|| Err(jsonrpc::Error::invalid_params("Document is not open")))
    }
}
