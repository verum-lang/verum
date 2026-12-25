//! Project API documentation. All formats consume the same parsed source index.
//! No verifier runs here and no user-supplied code examples are executed.

use crate::config::Config;
use crate::error::{CliError, Result};
use crate::ui;
use colored::Colorize;
use comrak::{Arena, Options, escape_commonmark_inline as inline, nodes::NodeValue};
use serde::Serialize;
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use verum_ast::{FileId, Span};
use verum_common::{List, Map, Set, Text};
use verum_fast_parser::{ParseResult, VerumParser};
use verum_lexer::{Lexer, TokenKind};
use verum_modules::documentation::{self, Documentation};
use walkdir::WalkDir;

const EVIDENCE: &str = "Source annotations describe requested checks. Proof evidence is not evaluated by this generator.";
const PARTIAL: &str = "Incomplete documentation. Parsing failed. Only declarations from a successfully parsed prefix can be shown.";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Html,
    Markdown,
    Json,
}

impl Format {
    fn extension(self) -> &'static str {
        match self {
            Self::Html => "html",
            Self::Markdown => "md",
            Self::Json => "json",
        }
    }
}

#[derive(Serialize)]
struct Index {
    schema_version: u8,
    title: Text,
    version: Text,
    description: Option<Text>,
    authors: List<Text>,
    evidence: &'static str,
    modules: List<Summary>,
}

#[derive(Serialize)]
struct Summary {
    source: Text,
    source_blake3: Text,
    coverage: Option<Coverage>,
    href: Text,
    declarations: usize,
    diagnostics: usize,
    partial: bool,
}

/// Count only public source declarations. A prefix recovered after a parse
/// error cannot supply a meaningful denominator, even when it looks complete.
#[derive(Clone, Copy, Serialize)]
struct Coverage {
    public_declarations: usize,
    described: usize,
    named_parameters: usize,
    documented_parameters: usize,
}

impl Summary {
    fn coverage_label(&self) -> Text {
        match self.coverage {
            Some(c) => format!(
                "{} of {} public declarations described · {} of {} named parameters documented",
                c.described, c.public_declarations, c.documented_parameters, c.named_parameters
            )
            .into(),
            None => "Coverage unknown".into(),
        }
    }
}

#[derive(Serialize)]
struct Page {
    schema_version: u8,
    source: Text,
    source_blake3: Text,
    coverage: Option<Coverage>,
    partial: bool,
    proof_evaluated: bool,
    overview: Text,
    items: List<Declaration>,
    issues: List<Diagnostic>,
}

#[derive(Serialize)]
struct Declaration {
    key: Text,
    anchor: Text,
    name: Text,
    kind: &'static str,
    public: bool,
    signature: Text,
    markdown: Text,
    params: List<Text>,
    verification_annotations: List<Text>,
    location: Location,
}

#[derive(Serialize)]
struct Diagnostic {
    code: Text,
    message: Text,
    location: Location,
}

#[derive(Serialize)]
struct Location {
    // One-based line and UTF-8 byte column, zero-based half-open byte range.
    line: usize,
    byte_column: usize,
    byte_start: u32,
    byte_end: u32,
}

pub fn execute(
    open: bool,
    document_private_items: bool,
    _no_deps: bool,
    format: &str,
) -> Result<()> {
    let format = match format {
        "html" => Format::Html,
        "markdown" | "md" => Format::Markdown,
        "json" => Format::Json,
        _ => {
            return Err(CliError::InvalidArgument(format!(
                "doc --format expects html, markdown or json, got '{format}'"
            )));
        }
    };
    let cog = Config::load(".")?.cog;
    let mut index = Index {
        schema_version: 1,
        title: cog.name,
        version: cog.version,
        description: cog.description,
        authors: cog.authors,
        evidence: EVIDENCE,
        modules: List::new(),
    };
    let src = Path::new("src");
    if !src.is_dir() {
        return Err(CliError::Custom("src/ directory not found".into()));
    }
    // A later public build may use another format or see fewer modules.
    // Never place private pages (even old JSON exports) under its web root.
    let output = Path::new(if document_private_items {
        "target/doc-private"
    } else {
        "target/doc"
    });
    fs::create_dir_all(output)?;
    ui::step(&format!("Documenting {} v{}", index.title, index.version));
    // Sort per directory and render one file at a time. Never interpret a
    // traversal failure as "there are no modules in that directory".
    for entry in WalkDir::new(src).follow_links(false).sort_by_file_name() {
        let entry = entry?;
        let path = entry.path();
        if !entry.file_type().is_file() || path.extension().is_none_or(|ext| ext != "vr") {
            continue;
        }
        let source = fs::read_to_string(path)?;
        let page = collect_page(path, &source, document_private_items)?;
        for issue in &page.issues {
            ui::warn(&format!(
                "{}:{}:{} [{}] {}",
                page.source,
                issue.location.line,
                issue.location.byte_column,
                issue.code,
                issue.message
            ));
        }

        let relative = path.strip_prefix(src).expect("WalkDir source root");
        let file = module_path(relative, format);
        let root = "../".repeat(file.components().count() - 1);
        let rendered = match format {
            Format::Html => html_page(&page, &root)?,
            Format::Markdown => markdown_page(&page, &root)?,
            Format::Json => serde_json::to_string_pretty(&page)?.into(),
        };
        let destination = output.join(&file);
        fs::create_dir_all(
            destination
                .parent()
                .expect("documentation output directory"),
        )?;
        fs::write(destination, rendered.as_bytes())?;
        index.modules.push(Summary {
            source_blake3: page.source_blake3,
            coverage: page.coverage,
            source: page.source,
            href: relative_href(&file)?,
            declarations: page.items.len(),
            diagnostics: page.issues.len(),
            partial: page.partial,
        });
    }

    let index_path = output.join("index").with_extension(format.extension());
    let rendered = match format {
        Format::Html => {
            fs::write(output.join("styles.css"), STYLES)?;
            html_index(&index)
        }
        Format::Markdown => markdown_index(&index),
        Format::Json => serde_json::to_string_pretty(&index)?.into(),
    };
    fs::write(&index_path, rendered.as_bytes())?;
    println!("Documentation: {}", index_path.display().to_string().cyan());
    let incomplete = index.modules.iter().filter(|m| m.partial).count();
    if incomplete > 0 {
        return Err(CliError::CompilationFailed(format!(
            "Incomplete documentation for {incomplete} module(s). See {} for the partial results.",
            index_path.display()
        )));
    }
    let declarations: usize = index.modules.iter().map(|m| m.declarations).sum();
    let diagnostics: usize = index.modules.iter().map(|m| m.diagnostics).sum();
    ui::success(&format!(
        "Documented {} modules ({declarations} declarations, {diagnostics} diagnostics)",
        index.modules.len()
    ));
    if open {
        open_in_browser(&index_path)?;
    }
    Ok(())
}

// Reserve index.* for the project. Keep the .vr suffix on every root
// index[.*] module, including index.vr.vr, so the mapping stays injective.
fn module_path(relative: &Path, format: Format) -> PathBuf {
    if relative.components().count() == 1
        && relative
            .to_str()
            .is_some_and(|s| s.get(..6).is_some_and(|p| p.eq_ignore_ascii_case("index.")))
    {
        return relative.with_extension(format!("vr.{}", format.extension()));
    }
    relative.with_extension(format.extension())
}

fn portable_path(path: &Path) -> Result<Text> {
    let name = path.to_str().ok_or_else(|| {
        CliError::InvalidArgument(format!("non-UTF-8 documentation path: {}", path.display()))
    })?;
    Ok(name.replace(std::path::MAIN_SEPARATOR, "/").into())
}

// Only path separators and unreserved bytes survive. In particular, a
// filename cannot supply a scheme, query string or fragment.
fn relative_href(path: &Path) -> Result<Text> {
    let mut url = Text::new();
    for b in portable_path(path)?.as_str().bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~' | b'/') {
            url.push(b as char);
        } else {
            write!(url, "%{b:02X}").expect("writing to Text");
        }
    }
    Ok(url)
}

fn parse_documentation(source: &str) -> ParseResult<Documentation> {
    let module = VerumParser::new().parse_module_str(source, FileId::new(0))?;
    Ok(documentation::collect(&module, source))
}

// Never invent declarations by matching text in comments, strings or
// unclosed scopes. Try a single bounded reparse at a token boundary.
fn recover_prefix(source: &str, before: usize) -> Documentation {
    let mut end = 0;
    let mut depth = 0usize;
    for token in Lexer::new(source, FileId::new(0)).map_while(|token| token.ok()) {
        let stop = token.span.end as usize;
        if stop > before {
            break;
        }
        match token.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                let Some(next) = depth.checked_sub(1) else {
                    break;
                };
                depth = next;
                if depth == 0 && matches!(token.kind, TokenKind::RBrace) {
                    end = stop;
                }
            }
            TokenKind::Semicolon if depth == 0 => end = stop,
            _ => {}
        }
    }
    if end == 0 || end == source.len() {
        return Documentation::default();
    }
    parse_documentation(&source[..end]).unwrap_or_default()
}

fn collect_page(path: &Path, source: &str, private: bool) -> Result<Page> {
    let mut lines = List::new();
    lines.push(0);
    lines.extend(source.match_indices('\n').map(|(offset, _)| offset + 1));
    let location = |span: Span| {
        let byte = span.start as usize;
        let line = lines.partition_point(|offset| *offset <= byte);
        Location {
            line,
            byte_column: byte - lines[line - 1] + 1,
            byte_start: span.start,
            byte_end: span.end,
        }
    };
    let mut issues = List::new();
    let (docs, partial) = match parse_documentation(source) {
        Ok(docs) => (docs, false),
        Err(errors) => {
            let start = errors
                .iter()
                .map(|e| e.span.start as usize)
                .min()
                .unwrap_or(0);
            for error in errors {
                issues.push(Diagnostic {
                    code: error.code.unwrap_or_else(|| "parse".into()),
                    message: error.kind.to_string().into(),
                    location: location(error.span),
                });
            }
            (recover_prefix(source, start), true)
        }
    };
    let coverage = (!partial).then(|| {
        let mut public_declarations = 0;
        let mut described = 0;
        let mut named_parameters = 0;
        for entry in docs.items.iter().filter(|item| item.public) {
            public_declarations += 1;
            described += usize::from(!entry.markdown.as_str().trim().is_empty());
            named_parameters += entry.params.len();
        }
        let missing = docs
            .issues
            .iter()
            .filter(|i| i.public && i.code == "DOC004")
            .count();
        Coverage {
            public_declarations,
            described,
            named_parameters,
            documented_parameters: named_parameters - missing,
        }
    });
    issues.extend(
        docs.issues
            .into_iter()
            .filter(|i| private || i.public)
            .map(|i| Diagnostic {
                code: i.code.into(),
                message: i.message,
                location: location(i.span),
            }),
    );
    let mut counts = Map::<Text, usize>::new();
    let items = docs
        .items
        .into_iter()
        .filter(|e| private || e.public)
        .map(|e| {
            let count = counts.entry(e.key.clone()).or_default();
            *count += 1;
            let anchor = if *count == 1 {
                e.key.clone()
            } else {
                format!("{}-{}", e.key, *count).into()
            };
            Declaration {
                key: e.key,
                anchor,
                name: e.name,
                kind: e.kind,
                signature: e.signature,
                public: e.public,
                markdown: e.markdown,
                params: e.params,
                verification_annotations: e.verification_annotations,
                location: location(e.span),
            }
        })
        .collect();
    Ok(Page {
        source_blake3: blake3::hash(source.as_bytes()).to_hex().to_string().into(),
        coverage,
        schema_version: 1,
        source: portable_path(path)?,
        partial,
        proof_evaluated: false,
        overview: docs.overview,
        items,
        issues,
    })
}

fn html(text: &str) -> Text {
    let mut out = Text::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            other => out.push(other),
        }
    }
    out
}

fn allowed_link(url: &str, anchors: &Set<&str>) -> bool {
    if let Some(id) = url.strip_prefix('#') {
        return anchors.contains(&id);
    }
    if url.contains(['\\', '<', '>']) || url.chars().any(|c| c.is_whitespace() || c.is_control()) {
        return false;
    }
    let Some((scheme, rest)) = url.split_once("://") else {
        return false;
    };
    if !(scheme.eq_ignore_ascii_case("https") || scheme.eq_ignore_ascii_case("http"))
        || rest.starts_with('/')
        || rest
            .split(['/', '?', '#'])
            .next()
            .is_some_and(|host| host.contains('@'))
    {
        return false;
    }
    reqwest::Url::parse(url)
        .is_ok_and(|u| u.has_host() && u.username().is_empty() && u.password().is_none())
}

// Keep the source symbol's spelling even on Markdown hosts which lowercase
// headings and drop punctuation. These generated IDs are the only literal
// HTML in Markdown. Never treat a user-authored HTML element as an anchor.
fn symbol_id(id: &str) -> bool {
    !id.is_empty()
        && id
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

fn link_targets(page: &Page) -> Set<&str> {
    let mut targets = Set::new();
    for d in &page.items {
        if d.key == d.anchor && symbol_id(&d.key) {
            targets.insert(d.key.as_str());
        } else {
            // DOC006. A generated disambiguator is useful for the menu but
            // a source link must never silently pick an overload.
            targets.remove(&d.key.as_str());
        }
    }
    targets
}

// Sanitize the parsed tree, not substrings. Markdown references, escaped
// destinations and autolinks all pass through the same URL policy. The
// JSON API intentionally retains the original Markdown as source data.
fn prose(raw: &str, anchors: &Set<&str>, format: Format, depth: u8) -> Result<Text> {
    use comrak::nodes::{NodeCode, NodeCodeBlock};

    if raw.is_empty() {
        return Ok(Text::new());
    }
    let arena = Arena::new();
    let mut options = Options::default();
    options.extension.table = true;
    options.extension.strikethrough = true;
    options.render.escape = true;
    let root = comrak::parse_document(&arena, raw, &options);
    // Collect before changing siblings. Keep the text/formatting of removed
    // links and image descriptions and discard only the destination.
    let mut unwrap = List::new();
    for node in root.descendants() {
        let mut data = node.data_mut();
        match &mut data.value {
            NodeValue::Image(_) | NodeValue::LinkReferenceDefinition(_) => unwrap.push(node),
            NodeValue::Link(link) if !allowed_link(&link.url, anchors) => unwrap.push(node),
            NodeValue::HtmlInline(s) => {
                data.value = NodeValue::Code(NodeCode::new(std::mem::take(s)));
            }
            NodeValue::HtmlBlock(block) => {
                data.value = NodeValue::CodeBlock(Box::new(NodeCodeBlock::fenced(
                    "html",
                    std::mem::take(&mut block.literal),
                )));
            }
            NodeValue::Heading(h) => h.level = (h.level + depth).min(6),
            _ => {}
        }
    }
    for node in unwrap {
        while let Some(child) = node.first_child() {
            node.insert_before(child);
        }
        node.detach();
    }
    let mut out = Text::new();
    match format {
        Format::Html => comrak::format_html(root, &options, &mut out),
        Format::Markdown => comrak::format_commonmark(root, &options, &mut out),
        Format::Json => unreachable!("JSON stores the source markup"),
    }
    .map_err(|_| CliError::Custom("Could not render documentation".into()))?;
    if format == Format::Html {
        out = out.replace("'", "&#x27;");
    }
    Ok(out)
}

fn html_start(title: &str, root: &str) -> Text {
    format!(r#"<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'self'; base-uri 'none'; form-action 'none'">
<title>{} · Verum API</title>
<link rel="stylesheet" href="{root}styles.css">
</head><body>
<header><a href="{root}index.html">Verum API</a></header><main>
"#, html(title)).into()
}

fn html_index(index: &Index) -> Text {
    let mut out = html_start(&index.title, "");
    out.push_str(&format!(
        "<h1>{} <small>v{}</small></h1>\n",
        html(&index.title),
        html(&index.version)
    ));
    if let Some(description) = &index.description {
        out.push_str(&format!("<p>{}</p>\n", html(description)));
    }
    if !index.authors.is_empty() {
        out.push_str(&format!("<p>By {}</p>\n", html(&index.authors.join(", "))));
    }
    out.push_str(&format!(
        "<p class=\"notice\">{EVIDENCE}</p>\n<h2>Modules</h2>\n<ul class=\"modules\">\n"
    ));
    for m in &index.modules {
        let state = if m.partial {
            "<strong>Incomplete</strong> "
        } else {
            ""
        };
        out.push_str(&format!(
            "<li><a href=\"{}\">{}</a> <span>{state}{} declarations · {} diagnostics · {}</span></li>\n",
            html(&m.href),
            html(&m.source),
            m.declarations,
            m.diagnostics,
            m.coverage_label()
        ));
    }
    out.push_str("</ul></main></body></html>\n");
    out
}

fn html_page(page: &Page, root: &str) -> Result<Text> {
    let mut out = html_start(&page.source, root);
    let anchors = link_targets(page);
    out.push_str(&format!("<h1>{}</h1>\n", html(&page.source)));
    if page.partial {
        out.push_str(&format!(
            "<p class=\"warning\"><strong>{PARTIAL}</strong></p>\n"
        ));
    }
    out.push_str(&prose(&page.overview, &anchors, Format::Html, 1)?);
    if !page.issues.is_empty() {
        out.push_str(&format!(
            "<details class=\"warning\"{}><summary>Diagnostics ({})</summary><ul>\n",
            if page.partial { " open" } else { "" },
            page.issues.len()
        ));
        for issue in &page.issues {
            out.push_str(&format!(
                "<li><code>{}</code> at {}:{} · {}</li>\n",
                html(&issue.code),
                issue.location.line,
                issue.location.byte_column,
                html(&issue.message)
            ));
        }
        out.push_str("</ul></details>\n");
    }
    if page.items.is_empty() {
        out.push_str("<p>No declarations in this view.</p>\n");
    } else {
        out.push_str("<nav aria-label=\"Declarations\"><a class=\"skip\" href=\"#api-content\">Skip to declarations</a><ul>\n");
        for d in &page.items {
            out.push_str(&format!(
                "<li><a href=\"#{}\">{}</a></li>\n",
                html(&d.anchor),
                html(&d.key)
            ));
        }
        out.push_str("</ul></nav>\n");
    }
    out.push_str("<section id=\"api-content\" aria-label=\"API details\">\n");
    for d in &page.items {
        let visibility = if d.public { "Public" } else { "Private" };
        out.push_str(&format!(
            r##"<div class="function-doc">
<div class="meta">{visibility} {} · line {} <a href="#{}" aria-label="Permalink to {}">#{}</a></div>
<h2 id="{}">{}</h2>
<pre class="signature"><code>{}</code></pre>
"##,
            html(d.kind),
            d.location.line,
            html(&d.anchor),
            html(&d.key),
            html(&d.key),
            html(&d.anchor),
            html(&d.name),
            html(&d.signature)
        ));
        out.push_str(&prose(&d.markdown, &anchors, Format::Html, 2)?);
        if !d.verification_annotations.is_empty()
            || matches!(
                d.kind,
                "function" | "method" | "theorem" | "lemma" | "corollary"
            )
        {
            out.push_str("<div class=\"evidence\"><span class=\"badge badge-unverified\">Unverified</span>\n<p>Proof evidence was not evaluated for this documentation.</p>\n");
            for annotation in &d.verification_annotations {
                out.push_str(&format!(
                    "<p><strong>Declared verification:</strong> <code>{}</code></p>\n",
                    html(annotation)
                ));
            }
            out.push_str("</div>\n");
        }
        out.push_str("</div>\n");
    }
    out.push_str("</section></main></body></html>\n");
    Ok(out)
}

fn markdown_index(index: &Index) -> Text {
    let mut out = Text::from(format!(
        "# {} v{}\n\n",
        inline(&index.title),
        inline(&index.version)
    ));
    if let Some(description) = &index.description {
        out.push_str(&format!("{}\n\n", inline(description)));
    }
    if !index.authors.is_empty() {
        out.push_str(&format!("By {}\n\n", inline(&index.authors.join(", "))));
    }
    out.push_str(&format!("{EVIDENCE}\n\n## Modules\n\n"));
    for m in &index.modules {
        let state = if m.partial { " **Incomplete**" } else { "" };
        out.push_str(&format!(
            "- [{}]({}){state} · {} declarations · {} diagnostics · {}\n",
            inline(&m.source),
            m.href,
            m.declarations,
            m.diagnostics,
            m.coverage_label()
        ));
    }
    out
}

fn code_fence(out: &mut Text, code: &str) {
    // Even a signature or attribute containing a fence is inert.
    let width = code.split(|c| c != '`').map(str::len).max().unwrap_or(0);
    let fence = "`".repeat((width + 1).max(3));
    out.push_str(&format!("{fence}verum\n{code}\n{fence}\n\n"));
}

fn markdown_page(page: &Page, root: &str) -> Result<Text> {
    let mut out = Text::from(format!(
        "[Verum API]({root}index.md)\n\n# {}\n\n",
        inline(&page.source)
    ));
    let anchors = link_targets(page);
    if page.partial {
        out.push_str(&format!("**{PARTIAL}**\n\n"));
    }
    out.push_str(&prose(&page.overview, &anchors, Format::Markdown, 1)?);
    out.push_str(&format!("\n\n{EVIDENCE}\n\n"));
    if !page.issues.is_empty() {
        out.push_str("## Diagnostics\n\n");
        for issue in &page.issues {
            out.push_str(&format!(
                "- {} at {}:{} · {}\n",
                inline(&issue.code),
                issue.location.line,
                issue.location.byte_column,
                inline(&issue.message)
            ));
        }
        out.push('\n');
    }
    for d in &page.items {
        let visibility = if d.public { "Public" } else { "Private" };
        if symbol_id(&d.anchor) {
            out.push_str(&format!("<a name=\"{}\"></a>\n\n", d.anchor));
        }
        out.push_str(&format!(
            "## {}\n\n{visibility} {} · line {}\n\n",
            inline(&d.key),
            inline(d.kind),
            d.location.line
        ));
        code_fence(&mut out, &d.signature);
        for annotation in &d.verification_annotations {
            out.push_str("Declared verification:\n\n");
            code_fence(&mut out, annotation);
        }
        out.push_str(&prose(&d.markdown, &anchors, Format::Markdown, 2)?);
        out.push_str("\n\n");
    }
    Ok(out)
}

const STYLES: &str = r#"
:root{color-scheme:light dark;--bg:#fff;--text:#182634;--muted:#485d70;--link:#005c9d;--line:#cbd5de;--subtle:#f1f6fa;--warn:#895400}
@media(prefers-color-scheme:dark){:root{--bg:#121923;--text:#e1ecf6;--muted:#a6bfd3;--link:#89ceff;--line:#3d5266;--subtle:#1c2a39;--warn:#ffcb73}}
*{box-sizing:border-box}
body{margin:auto;max-width:70rem;padding:0 clamp(1rem,5vw,4rem) 4rem;background:var(--bg);color:var(--text);font:1rem/1.65 system-ui,sans-serif;overflow-wrap:anywhere}
header{border-bottom:1px solid var(--line);padding:1rem 0;font-weight:700}
h1,h2,h3{line-height:1.25;scroll-margin-block-start:1rem}
h2:target{background:var(--subtle);outline:2px solid var(--link);outline-offset:.25rem}
a{color:var(--link);text-underline-offset:.18em}
a:focus-visible,summary:focus-visible{outline:3px solid var(--link);outline-offset:3px}
small,.meta,.evidence,.notice,.modules span{color:var(--muted);font-size:.9rem}
pre,code,nav{font: .94rem/1.55 ui-monospace,monospace}
code{background:var(--subtle);padding:.12rem .22rem;border-radius:.25rem}
pre{overflow:auto;padding:1rem;background:var(--subtle);border-radius:.5rem}
pre code{padding:0}
.signature{white-space:pre-wrap}
table{display:block;overflow:auto;border-collapse:collapse}
td,th{border:1px solid var(--line);padding:.45rem .75rem}
.modules,nav ul{list-style:none;padding:0}
.modules li,nav ul,.evidence{display:flex;flex-wrap:wrap;align-items:baseline;gap:.35rem 1rem}
.modules li{justify-content:space-between;padding:.75rem 0;border-bottom:1px solid var(--line)}
.warning,.notice{padding:.75rem 1rem;border-inline-start:3px solid currentColor;background:var(--subtle)}
.warning,.modules strong{color:var(--warn)}
summary{cursor:pointer}
.function-doc{border-top:1px solid var(--line);padding:2rem 0}
.function-doc h2{margin-top:.5rem}
.badge{background:var(--subtle);border-radius:1rem;padding:.1rem .6rem}
.evidence p{margin:0}
.skip:not(:focus){position:absolute;clip-path:inset(100%)}
"#;

fn open_in_browser(path: &Path) -> Result<()> {
    let opener = match std::env::consts::OS {
        "macos" => "open",
        "linux" | "freebsd" => "xdg-open",
        "windows" => "explorer.exe",
        os => {
            return Err(CliError::Custom(format!(
                "No document opener configured for {os}"
            )));
        }
    };
    std::process::Command::new(opener)
        .arg(path.canonicalize()?)
        .spawn()
        .map_err(|e| CliError::Custom(format!("Failed to start {opener}: {e}")))?;
    Ok(())
}

#[cfg(test)]
#[path = "../../tests/doc/verification_evidence.rs"]
mod verification_evidence;
