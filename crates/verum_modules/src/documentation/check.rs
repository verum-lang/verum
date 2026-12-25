//! Validate the Markdown syntax tree, not a regular expression over example text.
use super::{DocLink, Documentation, Issue};
use comrak::{Arena, Options, ResolvedReference, nodes::NodeValue, options::BrokenLinkReference};
use std::sync::Arc;
use verum_ast::Span;
use verum_common::{List, Map, Set, Text};

/// Distinguish a field from its accessor and methods on different generic
/// specializations. The short, ambiguous link must never pick the first item.
/// Only colliding public names pay for hashing. Descriptions, body edits and
/// source order do not affect the key. Identical declarations still get DOC006.
fn qualify_overloads(docs: &mut Documentation) {
    let mut groups = Map::<Text, List<usize>>::new();
    for (i, item) in docs
        .items
        .iter()
        .enumerate()
        .filter(|(_, item)| item.public)
    {
        groups.entry(item.key.clone()).or_default().push(i);
    }
    // A private backing field must not take the public accessor's anchor in
    // --document-private-items, even if the field appears first in source.
    for item in docs.items.iter_mut().filter(|item| !item.public) {
        if groups.contains_key(&item.key) {
            item.key = format!("{}-private-{}", item.key, item.kind.replace(' ', "-")).into();
        }
    }
    for group in groups.values().filter(|group| group.len() > 1) {
        let mut kinds = Map::new();
        for &i in group {
            *kinds.entry(docs.items[i].kind).or_insert(0usize) += 1;
        }
        for &i in group {
            let e = &mut docs.items[i];
            let kind = e.kind.replace(' ', "-");
            e.key = if kinds[&e.kind] == 1 {
                format!("{}-{kind}", e.key).into()
            } else {
                let digest = blake3::hash(e.signature.as_bytes()).to_hex();
                format!("{}-{kind}-{}", e.key, &digest.as_str()[..16]).into()
            };
        }
    }
}

pub(super) fn validate(docs: &mut Documentation, overview_lines: &[Span], source: &str) {
    qualify_overloads(docs);
    let mut targets: Map<Text, (usize, usize, Option<Span>, Option<Span>)> = Map::new();
    for e in &docs.items {
        let counts = targets.entry(e.key.clone()).or_default();
        counts.0 += 1;
        counts.2 = Some(e.span);
        if e.public {
            counts.3 = Some(e.span);
        }
        counts.1 += usize::from(e.public);
    }
    let mut check = Check {
        targets,
        issues: &mut docs.issues,
        links: &mut docs.links,
        source,
    };
    if let Some(span) = overview_lines.first() {
        check.markdown(
            &mut docs.overview,
            overview_lines,
            *span,
            true,
            &[],
            "module",
        );
    }
    for e in &mut docs.items {
        if check.targets[&e.key].1 > 1 && e.public {
            check.report(
                "DOC006",
                e.span,
                true,
                format!(
                    "Public documentation anchor `{}` has multiple declarations.",
                    e.key
                ),
            );
        }
        e.has_description = check.markdown(
            &mut e.markdown,
            &e.lines,
            e.span,
            e.public,
            &e.params,
            &e.key,
        );
        if e.public && !e.has_description {
            check.report(
                "DOC001",
                e.span,
                true,
                format!(
                    "Public {} `{}` needs a description. Add a `///` summary above the declaration.",
                    e.kind, e.key
                ),
            );
        }
    }
}

struct Check<'a> {
    source: &'a str,
    links: &'a mut List<DocLink>,
    targets: Map<Text, (usize, usize, Option<Span>, Option<Span>)>,
    issues: &'a mut List<Issue>,
}

fn shorthand(reference: BrokenLinkReference<'_>) -> Option<&str> {
    let name = reference.original.strip_prefix('`')?.strip_suffix('`')?;
    if name.is_empty()
        || !name
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
    {
        return None;
    }
    Some(name)
}

// The same visibility rule applies to summaries and formatted parameter
// descriptions. A reference definition, HTML comment or example has no prose.
fn visible_inline(value: &NodeValue) -> bool {
    match value {
        NodeValue::Text(text) => !text.trim().is_empty(),
        NodeValue::Code(code) => !code.literal.trim().is_empty(),
        _ => false,
    }
}

impl Check<'_> {
    fn report(&mut self, code: &'static str, span: Span, public: bool, message: impl Into<Text>) {
        self.issues.push(Issue {
            code,
            span,
            public,
            message: message.into(),
        });
    }

    fn markdown(
        &mut self,
        text: &mut Text,
        lines: &[Span],
        fallback: Span,
        public: bool,
        params: &[Text],
        owner: &str,
    ) -> bool {
        let mut documented = Set::new();
        let mut described = false;
        if !text.is_empty() {
            let arena = Arena::new();
            let root = {
                let mut options = Options::default();
                let scope = owner.rsplit_once('.').map(|(name, _)| name);
                let targets = &self.targets;
                // Prefer the declaring type for shorthand only. An explicit
                // fragment always names the exact module anchor.
                options.parse.broken_link_callback =
                    Some(Arc::new(move |r: BrokenLinkReference<'_>| {
                        let name = shorthand(r)?;
                        if let Some(scope) = scope
                            && !name.contains('.')
                        {
                            let qualified = Text::from(format!("{scope}.{name}"));
                            if targets.contains_key(&qualified) {
                                return Some(ResolvedReference::new(format!("#{qualified}"), ""));
                            }
                        }
                        Some(ResolvedReference::new(format!("#{name}"), ""))
                    }));
                comrak::parse_document(&arena, text, &options)
            };
            let mut links = false;
            // Check the source spelling as well as the tree. Escaped text
            // and character references can normalize to a literal '@param'.
            let tag_lines: Set<usize> = text
                .as_str()
                .lines()
                .enumerate()
                .filter_map(|(i, line)| {
                    (line.split_whitespace().next() == Some("@param")).then_some(i)
                })
                .collect();
            let mut param_line = None;
            for node in root.descendants() {
                let data = node.data.borrow();
                let line = data.sourcepos.start.line.saturating_sub(1);
                let at = lines.get(line).copied().unwrap_or(fallback);
                match &data.value {
                    NodeValue::Link(link) => {
                        if let Some(key) = link.url.strip_prefix('#') {
                            links = true;
                            let (all, visible, any_span, public_span) = self
                                .targets
                                .get(&Text::from(key))
                                .copied()
                                .unwrap_or_default();
                            let count = if public { visible } else { all };
                            if count == 1
                                && data.sourcepos.start.line == data.sourcepos.end.line
                                && let Some(target) = if public { public_span } else { any_span }
                                && let Some(comment) =
                                    self.source.get(at.start as usize..at.end as usize)
                                && (comment.starts_with("///") || comment.starts_with("//!"))
                            {
                                let base = 3 + usize::from(comment[3..].starts_with(' '));
                                let start = base + data.sourcepos.start.column.saturating_sub(1);
                                let end = base + data.sourcepos.end.column;
                                if comment.get(start..end).is_some_and(|s| s.starts_with('[')) {
                                    self.links.push(DocLink {
                                        span: Span::new(
                                            at.start + start as u32,
                                            at.start + end as u32,
                                            at.file_id,
                                        ),
                                        target,
                                    });
                                }
                            }
                            if count != 1 {
                                let reason = if count > 1 {
                                    "ambiguous"
                                } else if all > 0 {
                                    "private"
                                } else {
                                    "unknown"
                                };
                                self.report("DOC002",at,public,format!("Documentation of `{owner}` links to {reason} item `{key}`. Use a unique visible name from this module."));
                            }
                        }
                    }
                    NodeValue::Text(value)
                        if tag_lines.contains(&line)
                            && value.split_whitespace().next() == Some("@param")
                            && node.parent().is_some_and(|p| {
                                matches!(p.data.borrow().value, NodeValue::Paragraph)
                                    && p.parent().is_some_and(|block| block.same_node(root))
                            })
                            && node.previous_sibling().is_none_or(|prev| {
                                matches!(
                                    prev.data.borrow().value,
                                    NodeValue::SoftBreak | NodeValue::LineBreak
                                )
                            }) =>
                    {
                        param_line = Some(line);
                        let Some(name) = value.split_whitespace().nth(1) else {
                            self.report(
                                "DOC003",
                                at,
                                public,
                                format!("Missing parameter name after @param in `{owner}`."),
                            );
                            continue;
                        };
                        let name = name.trim_end_matches(':');
                        if !params.iter().any(|p| p.as_str() == name) {
                            self.report("DOC003",at,public,format!("`{owner}` has no named parameter `{name}`. Correct the @param name or remove the stale tag."));
                        } else if value.split_whitespace().nth(2).is_none()
                            && !node
                                .following_siblings()
                                .skip(1)
                                .flat_map(|sibling| sibling.descendants())
                                .take_while(|part| {
                                    let part = part.data.borrow();
                                    part.sourcepos.start.line == data.sourcepos.start.line
                                        && !matches!(
                                            part.value,
                                            NodeValue::SoftBreak | NodeValue::LineBreak
                                        )
                                })
                                .any(|part| visible_inline(&part.data.borrow().value))
                        {
                            self.report(
                                "DOC003",
                                at,
                                public,
                                format!("Describe parameter `{name}` after its name in `{owner}`."),
                            );
                        } else if !documented.insert(Text::from(name)) {
                            self.report(
                                "DOC003",
                                at,
                                public,
                                format!("Duplicate @param for `{name}` in `{owner}`."),
                            );
                        }
                    }
                    NodeValue::CodeBlock(block)
                        if block.fenced && block.info.trim() == "verum,check" =>
                    {
                        // Parsing is deliberately not execution, verification or type checking.
                        if let Err(errors) = verum_fast_parser::VerumParser::new()
                            .parse_module_script_str(&block.literal, fallback.file_id)
                        {
                            let reason = errors.first().map(|e| e.to_string()).unwrap_or_default();
                            self.report(
                                "DOC005",
                                at,
                                public,
                                format!(
                                    "Invalid syntax in checked example for `{owner}`. {reason}"
                                ),
                            );
                        }
                    }
                    other if param_line != Some(line) && visible_inline(other) => described = true,
                    _ => (),
                }
            }
            if links && text.contains("[`") {
                let mut output = String::new();
                if comrak::format_commonmark(root, &Options::default(), &mut output).is_ok() {
                    *text = Text::from(output);
                }
            }
        }
        for param in params {
            if !documented.contains(param) {
                self.report("DOC004",fallback,public,format!("Missing @param `{param}` for `{owner}`. Document the parameter using `@param {param} description`."));
            }
        }
        described
    }
}
