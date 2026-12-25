//! Definition lookup uses the parsed revision, never the document-wide
//! completion map. The latter deliberately merges equally named symbols.
use crate::{document::DocumentState, position_utils::ast_span_to_range};
use tower_lsp::lsp_types::{GotoDefinitionResponse, Location, Position, Range, Url};
use verum_ast::{
    Expr, ExprKind, FileId, FunctionDecl, Ident, Item, ItemKind, Module, Path, PathSegment, Span,
    Stmt, Type, TypeKind,
    decl::TypeDeclBody,
    expr::Block,
    visitor::{IterativeCallbacks, IterativeVisitor, VisitControl},
};
use verum_common::{Map, Text, span_utils::lsp::lsp_position_to_offset};

mod members;
pub(crate) use members::member_in_source;
mod scope;

/// Only a real reference with no local owner may be resolved by a project
/// or SDK lookup. A miss on a local member is not an unqualified import.
pub(crate) enum LocalResolution {
    Found(GotoDefinitionResponse),
    External {
        name: Text,
        types_only: bool,
    },
    Qualified {
        module: Text,
        name: Text,
        types_only: bool,
    },
    Member {
        owner: Text,
        name: Text,
        instance: bool,
        call: bool,
    },
    Unresolved,
}

#[derive(Default)]
enum Target {
    #[default]
    Missing,
    MissingType,
    Local(Span),
    Qualified {
        module: Text,
        types_only: bool,
    },
    Member {
        owner: Text,
        instance: bool,
        call: bool,
    },
    Ambiguous,
}

impl Target {
    fn add(&mut self, span: Span) {
        *self = match self {
            Self::Missing => Self::Local(span),
            Self::Local(previous) if *previous == span => Self::Local(span),
            _ => Self::Ambiguous,
        }
    }
}

fn declaration(item: &Item) -> Option<&Ident> {
    match &item.kind {
        ItemKind::Static(decl) => Some(&decl.name),
        _ => crate::project_context::declaration_name(item).or_else(|| item.kind.proof_item_name()),
    }
}

fn checked_range(text: &str, name: &str, span: Span) -> Option<Range> {
    // Synthetic names and spans from a different source must not become links.
    (text.get(span.start as usize..span.end as usize)? == name)
        .then(|| ast_span_to_range(&span, text))
}

/// Resolve a unique top-level declaration in an exact source snapshot.
pub(crate) fn declaration_in_source(module: &Module, source: &str, name: &str) -> Option<Range> {
    let mut matches = module
        .items
        .iter()
        .filter_map(declaration)
        .filter(|id| id.as_str() == name);
    let span = matches.next()?.span;
    if matches.next().is_some() {
        return None;
    }
    checked_range(source, name, span)
}

/// Find a definition within the open document.
pub fn goto_definition(
    document: &DocumentState,
    position: Position,
    uri: &Url,
) -> Option<GotoDefinitionResponse> {
    match resolve_definition(document, position, uri) {
        LocalResolution::Found(location) => Some(location),
        _ => None,
    }
}

pub(crate) fn resolve_definition(
    document: &DocumentState,
    position: Position,
    uri: &Url,
) -> LocalResolution {
    let Some(module) = &document.module else {
        return LocalResolution::Unresolved;
    };
    let Some(offset) =
        lsp_position_to_offset(position, &document.text).and_then(|n| u32::try_from(n).ok())
    else {
        return LocalResolution::Unresolved;
    };
    let Some(item) = module.items.iter().find(|item| contains(item.span, offset)) else {
        return LocalResolution::Unresolved;
    };
    let mut walker = IterativeVisitor::new(Lookup {
        document,
        module,
        offset,
        result: None,
        values: Map::new(),
        generics: Map::new(),
        self_owner: None,
        exhausted: false,
    });
    if walker.traverse_item(item).is_err() {
        return LocalResolution::Unresolved;
    }
    if walker.inner().result.is_none()
        && let Some(contract) = members::contract_at(item, offset)
        && walker.traverse_expr(contract).is_err()
    {
        return LocalResolution::Unresolved;
    }
    if walker.inner().exhausted {
        return LocalResolution::Unresolved;
    }
    match walker.into_inner().result {
        Some((name, Target::Local(span))) => {
            let Some(range) = checked_range(&document.text, name.as_str(), span) else {
                return LocalResolution::Unresolved;
            };
            LocalResolution::Found(GotoDefinitionResponse::Scalar(Location {
                uri: uri.clone(),
                range,
            }))
        }
        Some((name, Target::Missing)) => LocalResolution::External {
            name,
            types_only: false,
        },
        Some((name, Target::MissingType)) => LocalResolution::External {
            name,
            types_only: true,
        },
        Some((name, Target::Qualified { module, types_only })) => LocalResolution::Qualified {
            module,
            name,
            types_only,
        },
        Some((
            name,
            Target::Member {
                owner,
                instance,
                call,
            },
        )) => LocalResolution::Member {
            owner,
            name,
            instance,
            call,
        },
        _ => LocalResolution::Unresolved,
    }
}

fn contains(span: Span, offset: u32) -> bool {
    span.start <= offset && offset < span.end
}

#[derive(Clone)]
struct Binding {
    name: Span,
    owner: Option<Text>,
}

struct Lookup<'a> {
    document: &'a DocumentState,
    module: &'a Module,
    offset: u32,
    // None means no source identifier. Missing is an actual external reference.
    result: Option<(Text, Target)>,
    values: Map<Text, Option<Binding>>,
    generics: Map<Text, Span>,
    self_owner: Option<Text>,
    exhausted: bool,
}

impl Lookup<'_> {
    fn hit(&self, span: Span) -> bool {
        contains(span, self.offset)
    }

    fn selected(&mut self, id: &Ident, target: Target) {
        if self.result.is_none()
            && self.hit(id.span)
            && self
                .document
                .text
                .get(id.span.start as usize..id.span.end as usize)
                == Some(id.as_str())
        {
            let name = if id.as_str() == "Self" {
                self.self_owner.as_ref().unwrap_or(&id.name)
            } else {
                &id.name
            };
            self.result = Some((name.clone(), target));
        }
    }

    fn declare(&mut self, id: &Ident) {
        self.selected(id, Target::Local(id.span));
    }

    fn top(&self, name: &str, type_only: bool) -> Target {
        let mut target = Target::Missing;
        for item in &self.module.items {
            if type_only
                && !matches!(
                    item.kind,
                    ItemKind::Type(_) | ItemKind::Protocol(_) | ItemKind::Context(_)
                )
            {
                continue;
            }
            if let Some(id) = declaration(item).filter(|id| id.as_str() == name) {
                target.add(id.span);
            }
        }
        target
    }

    fn name(&self, name: &str, type_only: bool) -> Target {
        if !type_only && let Some(binding) = self.values.get_borrowed(name) {
            return binding
                .as_ref()
                .map_or(Target::Ambiguous, |b| Target::Local(b.name));
        }
        if let Some(span) = self.generics.get_borrowed(name) {
            return Target::Local(*span);
        }
        let type_only = type_only || name == "Self";
        let name = if name == "Self" {
            self.self_owner.as_deref().unwrap_or(name)
        } else {
            name
        };
        let mut target = self.top(name, type_only);
        if type_only && matches!(target, Target::Missing) {
            return Target::MissingType;
        }
        if !type_only && matches!(target, Target::Missing) {
            for item in &self.module.items {
                if let ItemKind::Type(ty) = &item.kind
                    && let TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) =
                        &ty.body
                {
                    for variant in variants.iter().filter(|v| v.name.as_str() == name) {
                        target.add(variant.name.span);
                    }
                }
            }
        }
        target
    }

    fn path(&mut self, path: &Path, type_only: bool) {
        for (i, segment) in path.segments.iter().enumerate() {
            let PathSegment::Name(id) = segment else {
                continue;
            };
            if !self.hit(id.span) {
                continue;
            }
            let target = match path.segments.as_slice() {
                [_] => self.name(id.as_str(), type_only),
                // A qualified pattern is a path, whereas the same spelling
                // in an expression is usually a chain of field accesses.
                segments if !type_only && i + 2 == segments.len() => {
                    if i == 0 {
                        self.name(id.as_str(), true)
                    } else {
                        Target::Qualified {
                            module: members::path_name(&segments[..i]),
                            types_only: true,
                        }
                    }
                }
                segments if !type_only && i + 1 == segments.len() => {
                    self.static_member(&members::path_name(&segments[..i]), id.as_str(), false)
                }
                segments if i + 1 == segments.len() => Target::Qualified {
                    module: members::path_name(&segments[..i]),
                    types_only: true,
                },
                _ => Target::Ambiguous,
            };
            self.selected(id, target);
        }
        if matches!(path.segments.as_slice(), [PathSegment::SelfValue]) && self.hit(path.span) {
            if let Some(name @ ("self" | "Self")) = self
                .document
                .text
                .get(path.span.start as usize..path.span.end as usize)
            {
                let original = if name == "Self" {
                    self.self_owner.as_deref().unwrap_or(name)
                } else {
                    name
                };
                self.result = Some((original.into(), self.name(name, type_only)));
            }
        }
    }

    fn visit_if_active(&self, span: Span) -> VisitControl {
        if self.result.is_none() && self.hit(span) {
            VisitControl::Descend
        } else {
            VisitControl::Prune
        }
    }
}

// Only descend through nodes enclosing the cursor. The visitor is iterative,
// and the active lexical scopes form a single outer-to-inner chain.
impl IterativeCallbacks for Lookup<'_> {
    fn enter_item(&mut self, item: &Item) -> VisitControl {
        if !self.hit(item.span) {
            return VisitControl::Prune;
        }
        if let Some(id) = declaration(item) {
            self.declare(id);
        }
        match &item.kind {
            ItemKind::Mount(mount) => {
                if let Some(id) = &mount.alias {
                    self.selected(id, Target::Missing);
                }
                self.mount(&mount.tree);
            }
            ItemKind::Type(ty) => {
                self.generics(&ty.generics);
                match &ty.body {
                    TypeDeclBody::Record(fields) => {
                        for field in fields {
                            self.declare(&field.name);
                        }
                    }
                    TypeDeclBody::Protocol(_) | TypeDeclBody::Coinductive(_) => {
                        self.self_owner = Some(ty.name.name.clone())
                    }
                    TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) => {
                        for variant in variants {
                            self.declare(&variant.name);
                        }
                    }
                    _ => {}
                }
            }
            ItemKind::Impl(decl) => self.implementation(decl),
            ItemKind::Protocol(decl) => {
                self.generics(&decl.generics);
                self.self_owner = Some(decl.name.name.clone());
            }
            _ => {}
        }
        self.visit_if_active(item.span)
    }

    fn enter_function(&mut self, func: &FunctionDecl) -> VisitControl {
        if !self.hit(func.span) {
            return VisitControl::Prune;
        }
        self.declare(&func.name);
        self.parameters(func);
        self.visit_if_active(func.span)
    }

    fn enter_block(&mut self, block: &Block) -> VisitControl {
        self.visit_if_active(block.span)
    }

    fn enter_stmt(&mut self, stmt: &Stmt) -> VisitControl {
        if self.result.is_some() || stmt.span.start > self.offset {
            return VisitControl::Prune;
        }
        self.statement(stmt);
        self.visit_if_active(stmt.span)
    }

    fn enter_type(&mut self, ty: &Type) -> VisitControl {
        if !self.hit(ty.span) || self.result.is_some() {
            return VisitControl::Prune;
        }
        match &ty.kind {
            TypeKind::Path(path) => self.path(path, true),
            TypeKind::Qualified {
                self_ty,
                assoc_name,
                ..
            }
            | TypeKind::AssociatedType {
                base: self_ty,
                assoc: assoc_name,
            } if self.hit(assoc_name.span) => {
                let target = members::declared_owner(self_ty).map_or(Target::Ambiguous, |owner| {
                    self.static_member(owner.as_str(), assoc_name.as_str(), false)
                });
                self.selected(assoc_name, target);
            }
            _ => {}
        }
        self.visit_if_active(ty.span)
    }

    fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
        if !self.hit(expr.span) || self.result.is_some() {
            return VisitControl::Prune;
        }
        self.expression_bindings(expr);
        match &expr.kind {
            ExprKind::Path(path) => self.path(path, false),
            ExprKind::MethodCall {
                receiver, method, ..
            } if self.hit(method.span) => {
                self.selected(method, self.member(receiver, method.as_str(), true));
            }
            ExprKind::Field {
                expr: receiver,
                field,
            }
            | ExprKind::OptionalChain {
                expr: receiver,
                field,
            } if self.hit(field.span) => {
                self.selected(field, self.member(receiver, field.as_str(), false));
            }
            ExprKind::Record { path, fields, .. } => {
                self.path(path, true);
                for field in fields {
                    if !self.hit(field.name.span) {
                        continue;
                    }
                    let name = field.name.as_str();
                    let target = if field.value.is_none() {
                        self.name(name, false)
                    } else {
                        self.field(members::path_name(&path.segments).as_str(), name)
                    };
                    self.selected(&field.name, target);
                }
            }
            _ => {}
        }
        self.visit_if_active(expr.span)
    }

    fn enter_path(&mut self, path: &Path) {
        // E.g. a generic bound or a variant in a match pattern.
        if self.result.is_none() && self.hit(path.span) {
            self.path(path, false);
        }
    }
}

/// Stand-alone source provider. The server reuses its current DocumentState
/// directly; only callers with raw text need to parse here.
#[derive(Default)]
pub struct SyntaxTreeDefinitionProvider;

impl SyntaxTreeDefinitionProvider {
    pub fn new() -> Self {
        Self
    }

    pub fn find_definition(
        &self,
        source: &str,
        file_id: FileId,
        position: Position,
        uri: &Url,
    ) -> Option<GotoDefinitionResponse> {
        let doc = DocumentState::with_source_mode_parsed_only(
            source.to_owned(),
            0,
            file_id,
            Default::default(),
        );
        goto_definition(&doc, position, uri)
    }
}
