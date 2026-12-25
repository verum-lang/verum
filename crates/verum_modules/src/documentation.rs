//! One source map for API pages, compiler checks and editor hovers.
//! Only parsed declarations can own an entry. Code samples are inert.
mod check;
use std::collections::BTreeMap;
use verum_ast::{
    Attribute, ExprKind, Ident, ItemKind, LiteralKind, Module, PatternKind, Span, TypeKind,
    Visibility,
    decl::{
        FunctionBody, FunctionDecl, FunctionParam, FunctionParamKind, ImplItemKind, ImplKind,
        ProtocolItem, ProtocolItemKind, TypeDeclBody,
    },
};
use verum_common::{List, Map, Text, well_known_types::type_names};
use verum_lexer::{Lexer, LosslessLexer, TokenKind, TriviaKind};

#[derive(Debug, Default)]
pub struct Documentation {
    pub overview: Text,
    pub items: List<Entry>,
    pub issues: List<Issue>,
    pub links: List<DocLink>,
}

/// A link confirmed by Markdown parsing and an unambiguous API declaration.
/// Both ranges are UTF-8 byte offsets into this source revision.
#[derive(Debug)]
pub struct DocLink {
    pub span: Span,
    pub target: Span,
}

#[derive(Debug)]
pub struct Entry {
    pub name: Text,
    pub key: Text,
    pub kind: &'static str,
    pub public: bool,
    pub signature: Text,
    pub markdown: Text,
    /// Visible summary content, independent of fenced examples and parameter tags.
    pub has_description: bool,
    pub span: Span,
    pub params: List<Text>,
    pub verification_annotations: List<Text>,
    lines: List<Span>,
}

#[derive(Debug)]
pub struct Issue {
    pub code: &'static str,
    pub message: Text,
    pub public: bool,
    pub span: Span,
}

/// Lex comments once. Only trivia leading a real token can document that
/// token. An intervening regular comment breaks attachment. Strings, block
/// comments and trailing examples cannot supply a public API description.
#[derive(Default)]
struct Block {
    text: Text,
    lines: List<Span>,
}

impl Block {
    fn push(&mut self, line: &str, span: Span) {
        if !self.lines.is_empty() {
            self.text.push('\n');
        }
        self.text.push_str(line);
        self.lines.push(span);
    }
}

#[derive(Default)]
struct Comments {
    overview: Block,
    before: BTreeMap<u32, Block>,
}

impl Comments {
    fn scan(module: &Module, source: &str) -> Self {
        let mut result = Self::default();
        if !source.contains("///") && !source.contains("//!") {
            return result;
        }
        for (index, token) in LosslessLexer::new(source, module.file_id)
            .tokenize()
            .into_iter()
            .enumerate()
        {
            let mut docs = Block::default();
            for part in token.leading_trivia.items {
                match part.kind {
                    TriviaKind::DocComment | TriviaKind::InnerDocComment
                        if !part.text.starts_with("////") =>
                    {
                        let line = &part.text[3..];
                        let line = line.strip_prefix(' ').unwrap_or(line);
                        if part.kind == TriviaKind::InnerDocComment {
                            if index == 0 {
                                result.overview.push(line, part.span);
                            }
                            docs = Block::default();
                        } else {
                            docs.push(line, part.span);
                        }
                    }
                    TriviaKind::Whitespace | TriviaKind::Newline => (),
                    _ => docs = Block::default(),
                }
            }
            if !docs.lines.is_empty() {
                result.before.insert(token.token.span.start, docs);
            }
        }
        result
    }

    fn take(
        &mut self,
        start: u32,
        name: &Ident,
        attrs: &[Attribute],
        source: &str,
        variant: bool,
    ) -> Block {
        let first = attrs.iter().map(|a| a.span.start).fold(start, u32::min);
        let mut block = Block::default();
        if let Some((&pos, _)) = self.before.range(..=name.span.start).next_back() {
            // Depending on the declaration the parser may start the span
            // at the visibility, the keyword or the attribute itself.
            if pos >= first
                || source.get(pos as usize..first as usize).is_some_and(|s| {
                    // The lexer attaches a leading variant comment to the pipe,
                    // while the variant span starts at its attributes or name.
                    if variant && s.trim() == "|" {
                        return true;
                    }
                    s.split_whitespace().all(|w| {
                        matches!(
                            w,
                            "public" | "pub" | "private" | "async" | "unsafe" | "meta" | "context"
                        )
                    })
                })
            {
                block = self.before.remove(&pos).unwrap_or_default();
            }
        }
        for attr in attrs.iter().filter(|a| a.is_named("doc")) {
            for arg in attr.args.iter().flatten() {
                if let ExprKind::Literal(lit) = &arg.kind
                    && let LiteralKind::Text(s) = &lit.kind
                {
                    for line in s.as_str().lines() {
                        block.push(line, attr.span);
                    }
                }
            }
        }
        block
    }
}

fn names(params: &[FunctionParam]) -> List<Text> {
    params
        .iter()
        .filter_map(|p| {
            if let FunctionParamKind::Regular { pattern, .. } = &p.kind
                && let PatternKind::Ident { name, .. } = &pattern.kind
            {
                Some(name.name.clone())
            } else {
                None
            }
        })
        .collect()
}

/// Some parser spans start before the attributes, others at the keyword.
/// Keep semantic attributes and literals verbatim, but never include @doc
/// metadata in a signature used to distinguish overloaded declarations.
fn declaration_signature(source: &str, span: Span, attrs: &[Attribute]) -> Option<Text> {
    let mut docs: List<_> = attrs
        .iter()
        .filter(|a| {
            a.is_named("doc")
                && a.span.file_id == span.file_id
                && a.span.start >= span.start
                && a.span.end <= span.end
        })
        .map(|a| a.span)
        .collect();
    let end = span.end as usize;
    let mut start = span.start as usize;
    if docs.is_empty() {
        return Some(source.get(start..end)?.trim().trim_end_matches(';').into());
    }
    docs.sort_by_key(|s| s.start);
    let mut output = Text::new();
    for doc in docs {
        output.push_str(source.get(start..doc.start as usize)?);
        // Consume the separator belonging to this attribute, preserving the
        // original whitespace after any preceding, non-document attribute.
        start = end - source.get(doc.end as usize..end)?.trim_start().len();
    }
    output.push_str(source.get(start..end)?);
    Some(output.as_str().trim().trim_end_matches(';').into())
}

/// Stop at the last actual opening brace before the first member. A
/// constraint, attribute or comment may itself contain braces.
fn header_before_body(
    source: &str,
    span: Span,
    first: Option<Span>,
    attrs: &[Attribute],
) -> Option<Text> {
    let end = first.map_or(span.end, |s| s.start.min(span.end));
    let prefix = source.get(span.start as usize..end as usize)?;
    let mut brace = None;
    for token in Lexer::new(prefix, span.file_id) {
        let token = token.ok()?;
        if matches!(token.kind, TokenKind::LBrace) {
            brace = Some(token.span.start);
        }
    }
    let header = declaration_signature(
        source,
        Span::new(span.start, span.start + brace?, span.file_id),
        attrs,
    )?;
    (!header.is_empty()).then_some(header)
}

struct Builder<'a> {
    source: &'a str,
    comments: Comments,
    items: List<Entry>,
}

impl Builder<'_> {
    fn entry(
        &mut self,
        kind: &'static str,
        name: &Ident,
        span: Span,
        attrs: &[Attribute],
        public: bool,
        owner: Option<&str>,
    ) -> &mut Entry {
        let docs = self
            .comments
            .take(span.start, name, attrs, self.source, kind == "variant");
        let key = owner
            .map(|o| Text::from(format!("{o}.{}", name.as_str())))
            .unwrap_or_else(|| name.name.clone());
        let signature =
            declaration_signature(self.source, span, attrs).unwrap_or_else(|| name.name.clone());
        let annotations = attrs
            .iter()
            .filter(|a| matches!(a.name.as_str(), "verify" | "proven"))
            .filter_map(|a| {
                self.source
                    .get(a.span.start as usize..a.span.end as usize)
                    .map(Text::from)
            })
            .collect();
        self.items.push(Entry {
            key,
            name: name.name.clone(),
            kind,
            public,
            signature,
            markdown: docs.text,
            has_description: false,
            span: name.span,
            params: List::new(),
            verification_annotations: annotations,
            lines: docs.lines,
        });
        self.items.last_mut().expect("just appended an API item")
    }

    fn function(
        &mut self,
        f: &FunctionDecl,
        body: Option<&FunctionBody>,
        span: Span,
        attrs: &[Attribute],
        public: bool,
        owner: Option<&str>,
    ) {
        let mut bound = span;
        if let Some(body) = body {
            bound.end = match body {
                FunctionBody::Block(b) => b.span.start,
                FunctionBody::Expr(e) => e.span.start,
            };
        }
        let entry = self.entry(
            if owner.is_some() {
                "method"
            } else {
                "function"
            },
            &f.name,
            bound,
            attrs,
            public,
            owner,
        );
        if matches!(body, Some(FunctionBody::Expr(_))) {
            entry.signature = entry.signature.trim_end_matches('=').trim_end().into();
        }
        entry.params = names(&f.params);
    }

    fn protocol(&mut self, members: &[ProtocolItem], owner: &str, public: bool) {
        for member in members {
            match &member.kind {
                // The parser keeps protocol default bodies outside FunctionDecl.
                ProtocolItemKind::Function { decl, default_impl } => self.function(
                    decl,
                    default_impl.as_ref().or(decl.body.as_ref()),
                    member.span,
                    &decl.attributes,
                    public,
                    Some(owner),
                ),
                ProtocolItemKind::Type { name, .. } => {
                    self.entry(
                        "associated type",
                        name,
                        member.span,
                        &[],
                        public,
                        Some(owner),
                    );
                }
                ProtocolItemKind::Const { name, .. } => {
                    self.entry(
                        "associated constant",
                        name,
                        member.span,
                        &[],
                        public,
                        Some(owner),
                    );
                }
                ProtocolItemKind::Axiom(decl) => {
                    self.entry("axiom", &decl.name, member.span, &[], public, Some(owner))
                        .params = names(&decl.params);
                }
            }
        }
    }
}

fn attributes(item: &verum_ast::Item) -> List<Attribute> {
    let mut attrs = item.attributes.clone();
    let extra = match &item.kind {
        ItemKind::Function(d) => &d.attributes,
        ItemKind::Type(d) => &d.attributes,
        ItemKind::Theorem(d) | ItemKind::Lemma(d) | ItemKind::Corollary(d) => &d.attributes,
        _ => return attrs,
    };
    for attr in extra {
        if !attrs.iter().any(|a| a.span == attr.span) {
            attrs.push(attr.clone());
        }
    }
    attrs
}

/// Extract and validate one parsed source file. No disk access, name lookup
/// outside the supplied module, plugin loading, or execution is performed.
pub fn collect(module: &Module, source: &str) -> Documentation {
    let mut b = Builder {
        source,
        comments: Comments::scan(module, source),
        items: List::new(),
    };
    // Traverse inline namespaces without growing the call stack. Children
    // inherit visibility, even when their own declaration says public.
    let mut pending = List::new();
    pending.push((&module.items, Text::new(), true));
    while let Some((items, namespace, parent_public)) = pending.pop() {
        let first = b.items.len();
        // Index all local owners before visiting implementations. A private
        // declaration overrides any primitive spelling, regardless of source
        // order. Do not infer public visibility from a method alone.
        let mut local_types = Map::<&str, bool>::new();
        for item in items {
            if let ItemKind::Type(t) = &item.kind {
                *local_types.entry(t.name.as_str()).or_insert(true) &=
                    t.visibility == Visibility::Public;
            }
        }
        for item in items {
            let attrs = attributes(item);
            let span = item.span;
            macro_rules! add {
                ($d:ident,$k:expr) => {
                    b.entry(
                        $k,
                        &$d.name,
                        span,
                        &attrs,
                        $d.visibility == Visibility::Public,
                        None,
                    )
                };
            }
            match &item.kind {
                ItemKind::Function(f) => b.function(
                    f,
                    f.body.as_ref(),
                    span,
                    &attrs,
                    f.visibility == Visibility::Public,
                    None,
                ),
                ItemKind::Type(t) => {
                    let public = t.visibility == Visibility::Public;
                    let owner = t.name.as_str();
                    let header = add!(t, "type");
                    match &t.body {
                        TypeDeclBody::Protocol(p) | TypeDeclBody::Coinductive(p) => {
                            header.signature = header_before_body(
                                source,
                                span,
                                p.items.first().map(|member| member.span),
                                &attrs,
                            )
                            .unwrap_or_else(|| format!("type {owner}").into());
                            b.protocol(&p.items, owner, public);
                        }
                        TypeDeclBody::Record(fields) => {
                            // Public signatures must never reproduce private field definitions.
                            header.signature = header_before_body(
                                source,
                                span,
                                fields.first().map(|f| f.span),
                                &attrs,
                            )
                            .unwrap_or_else(|| format!("type {owner}").into());
                            for f in fields {
                                b.entry(
                                    "field",
                                    &f.name,
                                    f.span,
                                    &f.attributes,
                                    public && f.visibility == Visibility::Public,
                                    Some(owner),
                                );
                            }
                        }
                        TypeDeclBody::Variant(variants) | TypeDeclBody::Inductive(variants) => {
                            for v in variants {
                                b.entry(
                                    "variant",
                                    &v.name,
                                    v.span,
                                    &v.attributes,
                                    public,
                                    Some(owner),
                                );
                            }
                        }
                        _ => (),
                    }
                }
                ItemKind::Impl(imp) => {
                    let ImplKind::Inherent(ty) = &imp.kind else {
                        continue;
                    };
                    let base = match &ty.kind {
                        TypeKind::Generic { base, .. } => base.as_ref(),
                        _ => ty,
                    };
                    // Int, Char, Text etc. have dedicated AST variants. Fixed-
                    // width scalars and Byte use ordinary single-segment paths.
                    // A qualified path is not a local owner even if its final
                    // segment happens to match a local type or a primitive.
                    let (owner, local) = match &base.kind {
                        TypeKind::Path(path) if path.segments.len() == 1 => {
                            (path.last_segment_name(), true)
                        }
                        TypeKind::Path(path) => {
                            let Some(spelling) =
                                source.get(path.span.start as usize..path.span.end as usize)
                            else {
                                continue;
                            };
                            (spelling, false)
                        }
                        TypeKind::Inferred | TypeKind::Unknown => continue,
                        kind => {
                            let Some(name) = kind.primitive_name() else {
                                continue;
                            };
                            (name, true)
                        }
                    };
                    if owner.is_empty() {
                        continue;
                    }
                    let owner_public = local
                        && local_types.get(&owner).copied().unwrap_or_else(|| {
                            type_names::is_primitive_value_type(owner) || owner == type_names::TEXT
                        });
                    let implementation =
                        header_before_body(source, span, imp.items.first().map(|m| m.span), &attrs);
                    let start = b.items.len();
                    for member in &imp.items {
                        let public = owner_public && member.visibility == Visibility::Public;
                        match &member.kind {
                            ImplItemKind::Function(f) => {
                                let attrs = if member.attributes.is_empty() {
                                    &f.attributes
                                } else {
                                    &member.attributes
                                };
                                b.function(
                                    f,
                                    f.body.as_ref(),
                                    member.span,
                                    attrs,
                                    public || (owner_public && f.visibility == Visibility::Public),
                                    Some(owner),
                                );
                            }
                            ImplItemKind::Const { name, .. } => {
                                b.entry(
                                    "constant",
                                    name,
                                    member.span,
                                    &member.attributes,
                                    public,
                                    Some(owner),
                                );
                            }
                            ImplItemKind::Type { name, .. } => {
                                b.entry(
                                    "associated type",
                                    name,
                                    member.span,
                                    &member.attributes,
                                    public,
                                    Some(owner),
                                );
                            }
                            ImplItemKind::Proof { .. } => (),
                        }
                    }
                    if let Some(header) = implementation {
                        for e in &mut b.items.as_mut_slice()[start..] {
                            e.signature = format!("{header} {{\n    {}\n}}", e.signature).into();
                        }
                    }
                }
                ItemKind::Protocol(d) => {
                    let e = add!(d, "protocol");
                    e.signature = header_before_body(
                        source,
                        span,
                        d.items.first().map(|member| member.span),
                        &attrs,
                    )
                    .unwrap_or_else(|| format!("protocol {}", d.name.as_str()).into());
                    b.protocol(
                        &d.items,
                        d.name.as_str(),
                        d.visibility == Visibility::Public,
                    );
                }
                ItemKind::Const(d) => {
                    add!(d, "constant");
                }
                ItemKind::Static(d) => {
                    add!(d, "static");
                }
                ItemKind::Module(d) => {
                    let e = add!(d, "module");
                    e.signature = format!("module {}", d.name.as_str()).into();
                    // Types and their companion namespaces may share a spelling.
                    if local_types.contains_key(&d.name.as_str()) {
                        e.key = format!("{}-module", d.name.as_str()).into();
                    }
                    if let Some(children) = &d.items {
                        pending.push((
                            children,
                            Text::from(format!("{namespace}{}.", d.name.as_str())),
                            parent_public && d.visibility == Visibility::Public,
                        ));
                    }
                }
                ItemKind::Context(d) => {
                    add!(d, "context").signature = format!("context {}", d.name.as_str()).into();
                    for f in &d.methods {
                        b.function(
                            f,
                            f.body.as_ref(),
                            f.span,
                            &f.attributes,
                            d.visibility == Visibility::Public,
                            Some(d.name.as_str()),
                        );
                    }
                }
                ItemKind::ContextGroup(d) => {
                    add!(d, "context group");
                }
                ItemKind::Predicate(d) => {
                    add!(d, "predicate").params = names(&d.params);
                }
                ItemKind::Meta(d) => {
                    add!(d, "meta").signature = format!("meta {}", d.name.as_str()).into();
                }
                ItemKind::Theorem(d) | ItemKind::Lemma(d) | ItemKind::Corollary(d) => {
                    let kind = item
                        .kind
                        .proof_item_kind()
                        .expect("proof declaration")
                        .tag();
                    let e = add!(d, kind);
                    e.signature = declaration_signature(
                        source,
                        Span::new(span.start, d.proposition.span.end, span.file_id),
                        &attrs,
                    )
                    .unwrap_or_else(|| d.name.name.clone());
                    e.params = names(&d.params);
                }
                ItemKind::Axiom(d) => {
                    add!(d, "axiom").params = names(&d.params);
                }
                _ => (),
            }
        }
        for e in &mut b.items.as_mut_slice()[first..] {
            if !namespace.is_empty() {
                e.key = format!("{namespace}{}", e.key).into();
            }
            e.public &= parent_public;
        }
    }
    b.items.sort_by_key(|e| e.span.start);
    let mut docs = Documentation {
        overview: b.comments.overview.text,
        items: b.items,
        issues: List::new(),
        links: List::new(),
    };
    check::validate(&mut docs, &b.comments.overview.lines, source);
    docs
}
