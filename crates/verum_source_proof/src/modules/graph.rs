//! Resolve only the supplied files. Parse each in its own source coordinate
//! system, then replace the input indices on edges with canonical ordinals.

use super::ModuleInput;
use crate::{SourceBinding, SourceSpan, sha256};
use sha2::{Digest, Sha256};
use verum_ast::{
    PathSegment,
    decl::{ItemKind, MountDecl, MountTreeKind, TheoremDecl, Visibility},
};
use verum_common::{List, Text, span::FileId};
use verum_proof::admission::{Diagnostic, MAX_DEPTH};

const MAX_MODULES: usize = 32;
const MAX_IMPORTS: usize = 128;
const MAX_FILE_BYTES: usize = 64 * 1024;
const MAX_TOTAL_BYTES: usize = 256 * 1024;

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
}

struct Parsed {
    index: usize,
    theorem: TheoremDecl,
    imports: List<Import>,
    binding: SourceBinding,
    canonical_sha256: Text,
}

fn error(code: &str, message: &str) -> Diagnostic {
    Diagnostic {
        stage: match code {
            "source_parse_error" | "invalid_source_span" | "parser_limit" => "parse",
            _ => "modules",
        }
        .into(),
        code: code.into(),
        message: message.into(),
    }
}

fn limit() -> Diagnostic {
    error(
        "module_limit",
        "The source graph exceeds its module, byte or import budget.",
    )
}

fn identifier(s: &str) -> bool {
    !matches!(s, "_" | "self" | "super" | "crate" | "cog")
        && s.len() <= 256
        && s.as_bytes()
            .first()
            .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn module_name(name: &str) -> bool {
    name.len() <= 256 && name.split('.').count() <= 16 && name.split('.').all(identifier)
}

fn find(inputs: &[ModuleInput], name: &str) -> Result<usize, Diagnostic> {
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

fn mount(inputs: &[ModuleInput], decl: MountDecl, exact: &str) -> Result<Import, Diagnostic> {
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
    })
}

fn parse(
    inputs: &[ModuleInput],
    index: usize,
    remaining: &mut usize,
) -> Result<Parsed, Diagnostic> {
    let input = &inputs[index];
    let file = FileId::new(index as u32);
    let source = input.source.as_str();
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(source, file)
        .map_err(|errors| {
            if let Some(e) = errors.iter().find(|e| e.kind.is_resource_limit()) {
                return error(
                    "parser_limit",
                    &format!(
                        "Module {} at byte {} reached a parser limit. {}",
                        input.name, e.span.start, e.kind
                    ),
                );
            }
            let offset = errors.first().map(|e| e.span.start).unwrap_or(0);
            error(
                "source_parse_error",
                &format!("Cannot parse module {} at byte {offset}.", input.name),
            )
        })?;
    let attributes = || {
        error(
            "unsupported_attributes",
            "Module and declaration attributes cannot be erased.",
        )
    };
    if !module.attributes.is_empty() {
        return Err(attributes());
    }
    let mut selected = None;
    let mut imports: List<Import> = List::new();
    let mut ranges = List::new();
    let mut previous = 0;
    for item in module.items {
        if !item.attributes.is_empty() {
            return Err(attributes());
        }
        let span = item.span;
        let invalid = || {
            error(
                "invalid_source_span",
                "Expected a nonempty AST span in its own module.",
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
                    return Err(error(
                        "unsupported_mount",
                        "Mount statements must precede the declaration.",
                    ));
                }
                *remaining = remaining.checked_sub(1).ok_or_else(limit)?;
                let edge = mount(inputs, decl, exact)?;
                if edge.target == index {
                    return Err(error("module_cycle", "A module cannot import itself."));
                }
                if imports.iter().any(|e| e.target == edge.target) {
                    return Err(error(
                        "duplicate_import",
                        "An imported declaration may occur only once.",
                    ));
                }
                if imports.iter().any(|e| e.local == edge.local) {
                    return Err(error(
                        "import_collision",
                        "Two imports bind the same local name.",
                    ));
                }
                imports.push(edge);
                ranges.push((span.start as usize, span.end as usize));
                continue;
            }
            ItemKind::Theorem(t) | ItemKind::Lemma(t) | ItemKind::Corollary(t) => t,
            _ => {
                return Err(error(
                    "unsupported_module_item",
                    "Only explicit mounts and one public proof declaration are supported.",
                ));
            }
        };
        if selected.is_some() {
            return Err(error(
                "ambiguous_declaration",
                "Each module must export exactly one declaration.",
            ));
        }
        if !theorem.visibility.is_public() {
            return Err(error(
                "unsupported_visibility",
                "Imported and root proofs must be public.",
            ));
        }
        // A flat source parameter or premise adds one nested Pi and Lam.
        // Bound the telescope before elaborating even an import-free leaf.
        if theorem.params.len().saturating_add(theorem.requires.len()) > MAX_DEPTH {
            return Err(error(
                "module_limit",
                "The declaration telescope exceeds the native depth budget.",
            ));
        }
        if !theorem.attributes.is_empty() || theorem.params.iter().any(|p| !p.attributes.is_empty())
        {
            return Err(attributes());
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
            return Err(error(
                "unsupported_module_item",
                "Expected a named proof with an explicit body.",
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
        error(
            "missing_declaration",
            "A public proof declaration is required.",
        )
    })?;
    if imports.iter().any(|edge| edge.local == theorem.name.name) {
        return Err(error(
            "import_collision",
            "An imported name shadows the local declaration.",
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

pub(super) fn resolve(inputs: &[ModuleInput], root: &str) -> Result<List<Node>, Diagnostic> {
    if inputs.len() > MAX_MODULES
        || inputs
            .iter()
            .any(|input| input.source.len() > MAX_FILE_BYTES)
        || inputs.iter().map(|input| input.source.len()).sum::<usize>() > MAX_TOTAL_BYTES
    {
        return Err(limit());
    }
    if !module_name(root) || inputs.iter().any(|input| !module_name(input.name.as_str())) {
        return Err(error(
            "invalid_module_name",
            "Expected a bounded dotted module identifier.",
        ));
    }
    for (i, input) in inputs.iter().enumerate() {
        if inputs[..i].iter().any(|other| input.name == other.name) {
            return Err(error(
                "duplicate_module",
                "A module name is bound more than once.",
            ));
        }
    }
    let root = find(inputs, root)?;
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
                return Err(error(
                    "missing_symbol",
                    "The target module does not export the exact mounted symbol.",
                ));
            }
            if !reachable[edge.target] {
                reachable[edge.target] = true;
                work.push(edge.target);
            }
        }
    }
    if reachable[..inputs.len()].contains(&false) {
        return Err(error(
            "unused_module",
            "An input lies outside the root's transitive dependencies.",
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
            .ok_or_else(|| error("module_cycle", "The proof dependencies contain a cycle."))?;
        let item = pending.remove(ready);
        let mut imports = List::with_capacity(item.imports.len());
        for edge in item.imports {
            let ordinal = order[edge.target]
                .ok_or_else(|| error("module_cycle", "An import is not ready."))?;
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
