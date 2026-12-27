//! Resolve only the supplied files. Parse each in its own source coordinate
//! system, then replace the input indices on edges with canonical ordinals.

use super::{ModuleFailure, ModuleInput};
use crate::{SourceBinding, SourceSpan, sha256};
use sha2::{Digest, Sha256};
use verum_ast::{
    PathSegment,
    decl::{ItemKind, MountDecl, MountTreeKind, TheoremDecl, Visibility},
};
use verum_common::{
    List, Maybe, Text,
    span::{FileId, Span},
};
use verum_proof::admission::{Diagnostic, MAX_DEPTH, ReplayOutcome};

pub(super) const MAX_MODULES: usize = 32;
pub(super) const MAX_IMPORTS: usize = 128;
pub(super) const MAX_FILE_BYTES: usize = 64 * 1024;
pub(super) const MAX_TOTAL_BYTES: usize = 256 * 1024;

pub(super) struct Node {
    pub(super) index: usize,
    pub(super) theorem: TheoremDecl,
    pub(super) imports: List<(Text, usize)>,
    pub(super) binding: SourceBinding,
    pub(super) canonical_sha256: Text,
}

struct Import {
    local: Text,
    target: usize,
    symbol: Text,
    span: Span,
}

struct Parsed {
    index: usize,
    theorem: TheoremDecl,
    imports: List<Import>,
    binding: SourceBinding,
    canonical_sha256: Text,
}

fn error(code: &str, message: &str) -> ModuleFailure {
    let diagnostic = Diagnostic {
        stage: match code {
            "source_parse_error" | "invalid_source_span" | "parser_limit" => "parse",
            _ => "modules",
        }
        .into(),
        code: code.into(),
        message: message.into(),
    };
    ModuleFailure {
        outcome: match code {
            "module_limit" | "parser_limit" => ReplayOutcome::ResourceExhausted,
            code if code.starts_with("unsupported_") => ReplayOutcome::Unsupported,
            _ => ReplayOutcome::Rejected,
        },
        diagnostic,
        module: None,
        span: None,
    }
}

/// Bind a failure only to the originating file and the submitted UTF-8
/// bytes. Neither a canonicalized mount order nor the source text is sent.
pub(super) fn source_span(input: &ModuleInput, index: usize, span: Span) -> Maybe<SourceSpan> {
    if span.file_id != FileId::new(index as u32) || span.start >= span.end {
        return None;
    }
    let bytes = input.source.get(span.start as usize..span.end as usize)?;
    Some(SourceSpan {
        start: span.start,
        end: span.end,
        sha256: sha256(bytes.as_bytes()),
    })
}

fn located(
    inputs: &[ModuleInput],
    index: usize,
    span: Maybe<Span>,
    mut failure: ModuleFailure,
) -> ModuleFailure {
    let input = &inputs[index];
    if module_name(input.name.as_str()) {
        failure.module = Some(input.name.clone());
        failure.span = span.and_then(|span| source_span(input, index, span));
    }
    failure
}

pub(super) fn identifier(s: &str) -> bool {
    !matches!(s, "_" | "self" | "super" | "crate" | "cog")
        && s.len() <= 256
        && s.as_bytes()
            .first()
            .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub(super) fn module_name(name: &str) -> bool {
    name.len() <= 256 && name.split('.').count() <= 16 && name.split('.').all(identifier)
}

fn find(inputs: &[ModuleInput], name: &str) -> Result<usize, ModuleFailure> {
    inputs
        .iter()
        .position(|input| input.name.as_str() == name)
        .ok_or_else(|| {
            error(
                "missing_module",
                &format!("No source was supplied for module {name}."),
            )
        })
}

// Hash complete mount statements in byte order. Keep every gap (including
// comments), the declaration, and all other source bytes in place. These
// slices come from validated, ordered, disjoint AST spans in one file.
fn canonical_hash(source: &[u8], ranges: &[(usize, usize)]) -> Text {
    let mut statements: List<&[u8]> = ranges.iter().map(|&(a, b)| &source[a..b]).collect();
    statements.sort();
    let mut digest = Sha256::new();
    let mut cursor = 0;
    for (&(start, end), statement) in ranges.iter().zip(statements) {
        digest.update(&source[cursor..start]);
        digest.update(statement);
        cursor = end;
    }
    digest.update(&source[cursor..]);
    hex::encode(digest.finalize()).into()
}

fn mount(
    inputs: &[ModuleInput],
    decl: MountDecl,
    exact: &str,
    span: Span,
) -> Result<Import, ModuleFailure> {
    let unsupported = || {
        error(
            "unsupported_mount",
            "Expected a private mount of one qualified symbol with at most one alias.",
        )
    };
    let MountTreeKind::Path(path) = decl.tree.kind else {
        return Err(unsupported());
    };
    // The parser mirrors a simple top-level alias onto its tree. Never
    // resolve two different representations by giving one precedence.
    if decl.visibility != Visibility::Private
        || decl.alias != decl.tree.alias
        || !exact.starts_with("mount")
        || !exact.ends_with(';')
        || !(2..=17).contains(&path.segments.len())
    {
        return Err(unsupported());
    }
    let Some((PathSegment::Name(symbol), prefix)) = path.segments.split_last() else {
        return Err(unsupported());
    };
    let mut qualifier = Text::new();
    for segment in prefix {
        let PathSegment::Name(name) = segment else {
            return Err(unsupported());
        };
        if !qualifier.is_empty() {
            qualifier.push('.');
        }
        qualifier.push_str(name.as_str());
    }
    let local = decl.alias.as_ref().unwrap_or(symbol);
    if !module_name(qualifier.as_str())
        || !identifier(symbol.as_str())
        || !identifier(local.as_str())
    {
        return Err(unsupported());
    }
    Ok(Import {
        target: find(inputs, qualifier.as_str())?,
        symbol: symbol.name.clone(),
        local: local.name.clone(),
        span,
    })
}

fn parse(
    inputs: &[ModuleInput],
    index: usize,
    remaining: &mut usize,
) -> Result<Parsed, ModuleFailure> {
    let input = &inputs[index];
    let file = FileId::new(index as u32);
    let source = input.source.as_str();
    let here = |span: Span, problem| located(inputs, index, Some(span), problem);
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(source, file)
        .map_err(|errors| {
            // Parser diagnostics may contain tokens from confidential input.
            let limit = errors.iter().find(|e| e.kind.is_resource_limit());
            let span = limit.or_else(|| errors.first()).map(|e| e.span);
            let offset = span.map(|s| s.start).unwrap_or(0);
            let diagnostic = if limit.is_some() {
                error(
                    "parser_limit",
                    &format!("Parser limit reached at byte {offset}."),
                )
            } else {
                error(
                    "source_parse_error",
                    &format!("Invalid syntax at byte {offset}."),
                )
            };
            located(inputs, index, span, diagnostic)
        })?;
    let attributes = || {
        error(
            "unsupported_attributes",
            "Module and declaration attributes cannot be erased.",
        )
    };
    if let Some(attr) = module.attributes.first() {
        return Err(here(attr.span, attributes()));
    }
    let mut selected = None;
    let mut imports: List<Import> = List::new();
    let mut ranges = List::new();
    let mut previous = 0;
    for item in module.items {
        if let Some(attr) = item.attributes.first() {
            return Err(here(attr.span, attributes()));
        }
        let span = item.span;
        let problem = |code: &str, message: &str| here(span, error(code, message));
        let invalid = || {
            located(
                inputs,
                index,
                None,
                error(
                    "invalid_source_span",
                    "Expected a nonempty AST span in its own module.",
                ),
            )
        };
        let exact = source
            .get(span.start as usize..span.end as usize)
            .filter(|slice| !slice.is_empty() && span.file_id == file && previous <= span.start)
            .ok_or_else(invalid)?;
        previous = span.end;
        let theorem = match item.kind {
            ItemKind::Mount(decl) => {
                if selected.is_some() {
                    return Err(problem(
                        "unsupported_mount",
                        "Mount statements must precede the declaration.",
                    ));
                }
                *remaining = remaining.checked_sub(1).ok_or_else(|| {
                    problem(
                        "module_limit",
                        &format!("The graph exceeds {MAX_IMPORTS} imports."),
                    )
                })?;
                let edge = mount(inputs, decl, exact, span).map_err(|err| here(span, err))?;
                if edge.target == index {
                    return Err(problem(
                        "module_cycle",
                        &format!("Dependency cycle {} -> {}.", input.name, input.name),
                    ));
                }
                if imports.iter().any(|e| e.target == edge.target) {
                    return Err(problem(
                        "duplicate_import",
                        &format!("Module {} is already mounted.", inputs[edge.target].name),
                    ));
                }
                if let Some(first) = imports.iter().find(|e| e.local == edge.local) {
                    return Err(problem(
                        "import_collision",
                        &format!(
                            "Both {} and {} bind the local name {}.",
                            inputs[first.target].name, inputs[edge.target].name, edge.local
                        ),
                    ));
                }
                imports.push(edge);
                ranges.push((span.start as usize, span.end as usize));
                continue;
            }
            ItemKind::Theorem(t) | ItemKind::Lemma(t) | ItemKind::Corollary(t) => t,
            _ => {
                return Err(problem(
                    "unsupported_module_item",
                    "Only explicit mounts and one public proof declaration are supported.",
                ));
            }
        };
        let declaration = if identifier(theorem.name.as_str()) {
            theorem.name.as_str()
        } else {
            "<declaration>"
        };
        if selected.is_some() {
            return Err(problem(
                "ambiguous_declaration",
                &format!(
                    "Unexpected second proof {declaration}. Each module exports exactly one declaration."
                ),
            ));
        }
        if !theorem.visibility.is_public() {
            return Err(problem(
                "unsupported_visibility",
                &format!("Proof {declaration} must be public."),
            ));
        }
        // A flat source parameter or premise adds one nested Pi and Lam.
        // Bound the telescope before elaborating even an import-free leaf.
        if theorem.params.len().saturating_add(theorem.requires.len()) > MAX_DEPTH {
            return Err(problem(
                "module_limit",
                &format!("Proof {declaration} exceeds {MAX_DEPTH} parameters and premises."),
            ));
        }
        if let Some(attr) = theorem
            .attributes
            .first()
            .or_else(|| theorem.params.iter().find_map(|p| p.attributes.first()))
        {
            return Err(here(attr.span, attributes()));
        }
        if theorem.span != span || theorem.name.span.file_id != file {
            return Err(invalid());
        }
        // The parser also maps a standalone 'proof' item to TheoremDecl.
        // Require the explicit exported declaration form of this profile.
        let mut words = exact.split_whitespace();
        if !matches!(words.next(), Some("pub" | "public"))
            || !matches!(words.next(), Some("theorem" | "lemma" | "corollary"))
            || !identifier(theorem.name.as_str())
            || theorem.proof.is_none()
        {
            return Err(problem(
                "unsupported_module_item",
                &format!(
                    "Expected a named public theorem, lemma or corollary with an explicit body for {declaration}."
                ),
            ));
        }
        let binding = SourceBinding {
            sha256: sha256(source.as_bytes()),
            declaration: theorem.name.as_str().into(),
            span: Some(SourceSpan {
                start: span.start,
                end: span.end,
                sha256: sha256(exact.as_bytes()),
            }),
        };
        selected = Some((theorem, binding));
    }
    let (theorem, binding) = selected.ok_or_else(|| {
        located(
            inputs,
            index,
            None,
            error(
                "missing_declaration",
                "A public proof declaration is required.",
            ),
        )
    })?;
    if let Some(edge) = imports.iter().find(|edge| edge.local == theorem.name.name) {
        return Err(here(
            edge.span,
            error(
                "import_collision",
                &format!(
                    "The import from {} shadows proof {}.",
                    inputs[edge.target].name, edge.local
                ),
            ),
        ));
    }
    imports.sort_by(|a, b| a.local.cmp(&b.local));
    let canonical_sha256 = canonical_hash(source.as_bytes(), ranges.as_slice());
    Ok(Parsed {
        index,
        theorem,
        imports,
        binding,
        canonical_sha256,
    })
}

/// When Kahn's queue stalls, some remaining nodes may only *depend* on
/// a cycle. Follow unresolved edges until a repeated vertex proves a real
/// cycle. The last import closes it. Each visit before that is distinct.
fn cycle(inputs: &[ModuleInput], pending: &[Parsed]) -> ModuleFailure {
    let mut current = pending.iter().min_by_key(|item| &inputs[item.index].name);
    let mut path = List::<usize>::new();
    while let Some(item) = current {
        path.push(item.index);
        // Imports were sorted by local name, so the witness does not depend
        // on either the input file order or the order of mount statements.
        let Some((edge, next)) = item.imports.iter().find_map(|edge| {
            pending
                .iter()
                .find(|node| node.index == edge.target)
                .map(|next| (edge, next))
        }) else {
            break;
        };
        if let Some(start) = path.iter().position(|&i| i == edge.target) {
            let mut message = Text::from("Dependency cycle ");
            for &index in &path.as_slice()[start..] {
                message.push_str(inputs[index].name.as_str());
                message.push_str(" -> ");
            }
            message.push_str(inputs[edge.target].name.as_str());
            message.push('.');
            return located(
                inputs,
                item.index,
                Some(edge.span),
                error("module_cycle", &message),
            );
        }
        current = Some(next);
    }
    // An unresolved graph without a cycle would be an internal inconsistency.
    super::protocol().into()
}

pub(super) fn resolve(inputs: &[ModuleInput], root: &str) -> Result<List<Node>, ModuleFailure> {
    if inputs.len() > MAX_MODULES {
        return Err(error(
            "module_limit",
            &format!("The graph exceeds {MAX_MODULES} modules."),
        ));
    }
    if let Some(index) = inputs
        .iter()
        .position(|input| input.source.len() > MAX_FILE_BYTES)
    {
        return Err(located(
            inputs,
            index,
            None,
            error(
                "module_limit",
                &format!("Module source exceeds {MAX_FILE_BYTES} bytes."),
            ),
        ));
    }
    if inputs.iter().map(|input| input.source.len()).sum::<usize>() > MAX_TOTAL_BYTES {
        return Err(error(
            "module_limit",
            &format!("The graph exceeds {MAX_TOTAL_BYTES} source bytes."),
        ));
    }
    if !module_name(root) {
        return Err(error(
            "invalid_module_name",
            "The root must be a bounded dotted module identifier.",
        ));
    }
    if let Some(index) = inputs
        .iter()
        .position(|input| !module_name(input.name.as_str()))
    {
        return Err(error(
            "invalid_module_name",
            &format!("Invalid module identifier in input {}.", index + 1),
        ));
    }
    for (i, input) in inputs.iter().enumerate() {
        if let Some(first) = inputs[..i]
            .iter()
            .position(|other| input.name == other.name)
        {
            return Err(located(
                inputs,
                i,
                None,
                error(
                    "duplicate_module",
                    &format!("Inputs {} and {} name the same module.", first + 1, i + 1),
                ),
            ));
        }
    }
    let root = find(inputs, root).map_err(|mut failure| {
        failure.module = Some(root.into());
        failure
    })?;
    let mut remaining = MAX_IMPORTS;
    let mut pending = List::with_capacity(inputs.len());
    for i in 0..inputs.len() {
        pending.push(parse(inputs, i, &mut remaining)?);
    }
    let mut reachable = [false; MAX_MODULES];
    reachable[root] = true;
    let mut work = List::from(vec![root]);
    while let Some(i) = work.pop() {
        for edge in &pending[i].imports {
            if pending[edge.target].theorem.name.name != edge.symbol {
                return Err(located(
                    inputs,
                    i,
                    Some(edge.span),
                    error(
                        "missing_symbol",
                        &format!(
                            "Module {} exports {} instead of {}.",
                            inputs[edge.target].name,
                            pending[edge.target].theorem.name.name,
                            edge.symbol
                        ),
                    ),
                ));
            }
            if !reachable[edge.target] {
                reachable[edge.target] = true;
                work.push(edge.target);
            }
        }
    }
    if let Some(item) = pending
        .iter()
        .filter(|node| !reachable[node.index])
        .min_by_key(|item| &inputs[item.index].name)
    {
        return Err(located(
            inputs,
            item.index,
            Some(item.theorem.span),
            error(
                "unused_module",
                &format!(
                    "Proof {} lies outside the dependencies of {}.",
                    item.theorem.name.name, inputs[root].name
                ),
            ),
        ));
    }

    // Kahn's algorithm with a lexical tie break. The module cap bounds this
    // linear ready-set search. Reachability forces the root to be last.
    let mut order = [None; MAX_MODULES];
    let mut result = List::with_capacity(inputs.len());
    while !pending.is_empty() {
        let ready = pending
            .iter()
            .enumerate()
            .filter(|(_, item)| item.imports.iter().all(|edge| order[edge.target].is_some()))
            .min_by_key(|(_, item)| &inputs[item.index].name)
            .map(|(i, _)| i)
            .ok_or_else(|| cycle(inputs, pending.as_slice()))?;
        let item = pending.remove(ready);
        let mut imports = List::with_capacity(item.imports.len());
        for edge in item.imports {
            let ordinal = order[edge.target].ok_or_else(super::protocol)?;
            imports.push((edge.local, ordinal));
        }
        order[item.index] = Some(result.len());
        result.push(Node {
            index: item.index,
            theorem: item.theorem,
            imports,
            binding: item.binding,
            canonical_sha256: item.canonical_sha256,
        });
    }
    Ok(result)
}
