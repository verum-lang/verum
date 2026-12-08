//! LSP Document Link provider for Verum `mount` statements and external `module` declarations.
//!
//! Resolves `mount` paths (including relative `./foo.vr` file mounts, nested
//! `mount foo.{A, B}` trees, `super.` / `cog.` / sibling modules, and already
//! resolved `MountResolution` bindings) to real `file://` target URIs with
//! exact UTF-16 LSP ranges.

use std::path::{Component, Path, PathBuf};
use tower_lsp::lsp_types::*;
use verum_ast::decl::{MountTree, MountTreeKind};
use verum_ast::ty::PathSegment;
use verum_ast::ItemKind;

use crate::document::DocumentState;
use crate::position_utils::ast_span_to_range;
use crate::project_context::MountResolution;

/// Compute clickable `DocumentLink`s for `mount` and external `module` items in `document`.
pub fn document_links(
    document: &DocumentState,
    doc_uri: &Url,
    workspace_root: Option<&Path>,
) -> Option<Vec<DocumentLink>> {
    let module = document.module.as_ref()?;
    let doc_path = doc_uri.to_file_path().ok();
    let doc_dir = doc_path.as_deref().and_then(Path::parent);
    let mut links = Vec::new();

    for item in module.items.iter() {
        match &item.kind {
            ItemKind::Mount(mount) => {
                // First prefer project-resolved mount targets when available.
                let project_target = document
                    .mount_resolutions
                    .get(&item.span.start)
                    .and_then(|res| match res {
                        MountResolution::Resolved { bindings } => {
                            document.project_bindings.as_slice().get(bindings.clone()).and_then(|slice| {
                                slice
                                    .iter()
                                    .find_map(|b| b.definition.as_ref().map(|loc| loc.uri.clone()))
                            })
                        }
                        MountResolution::Unresolved { .. } => None,
                    });

                collect_mount_tree_links(
                    &mount.tree,
                    &document.text,
                    doc_dir,
                    workspace_root,
                    project_target.as_ref(),
                    &mut links,
                );
            }
            ItemKind::Module(mod_decl) if mod_decl.items.is_none() => {
                let name = mod_decl.name.as_str();
                if let Some(target_uri) = resolve_external_module(name, doc_path.as_deref(), workspace_root)
                {
                    let range = ast_span_to_range(&mod_decl.name.span, &document.text);
                    links.push(DocumentLink {
                        range,
                        target: Some(target_uri),
                        tooltip: Some(format!("Open module `{name}`")),
                        data: None,
                    });
                }
            }
            _ => {}
        }
    }

    if links.is_empty() {
        None
    } else {
        Some(links)
    }
}

fn collect_mount_tree_links(
    tree: &MountTree,
    text: &str,
    doc_dir: Option<&Path>,
    workspace_root: Option<&Path>,
    project_target: Option<&Url>,
    out: &mut Vec<DocumentLink>,
) {
    match &tree.kind {
        MountTreeKind::File { path, span } => {
            if let Some(target) =
                resolve_relative_file_mount(path.as_str(), doc_dir, workspace_root)
                    .or_else(|| project_target.cloned())
            {
                let range = ast_span_to_range(span, text);
                out.push(DocumentLink {
                    range,
                    target: Some(target),
                    tooltip: Some(format!("Open `{}`", path.as_str())),
                    data: None,
                });
            }
        }
        MountTreeKind::Path(path) | MountTreeKind::Glob(path) => {
            if let Some(target) = project_target
                .cloned()
                .or_else(|| resolve_module_path(path, doc_dir, workspace_root))
            {
                let range = ast_span_to_range(&path.span, text);
                let display = format_ast_path(path);
                out.push(DocumentLink {
                    range,
                    target: Some(target),
                    tooltip: Some(format!("Open module `{display}`")),
                    data: None,
                });
            }
        }
        MountTreeKind::Nested { prefix, .. } => {
            if let Some(target) = project_target
                .cloned()
                .or_else(|| resolve_module_path(prefix, doc_dir, workspace_root))
            {
                let range = ast_span_to_range(&prefix.span, text);
                let display = format_ast_path(prefix);
                out.push(DocumentLink {
                    range,
                    target: Some(target),
                    tooltip: Some(format!("Open module `{display}`")),
                    data: None,
                });
            }
        }
    }
}

fn format_ast_path(path: &verum_ast::Path) -> String {
    let mut parts = Vec::new();
    for seg in &path.segments {
        match seg {
            PathSegment::Name(ident) => parts.push(ident.as_str().to_string()),
            PathSegment::SelfValue => parts.push("self".to_string()),
            PathSegment::Super => parts.push("super".to_string()),
            PathSegment::Cog => parts.push("cog".to_string()),
            PathSegment::Relative => {}
        }
    }
    parts.join(".")
}

fn resolve_relative_file_mount(
    rel_path: &str,
    doc_dir: Option<&Path>,
    workspace_root: Option<&Path>,
) -> Option<Url> {
    let base = doc_dir?;
    let candidate = normalize_lexical(&base.join(rel_path));
    if !candidate.is_file() {
        return None;
    }
    // Enforce workspace containment when a workspace root is known.
    if let Some(root) = workspace_root {
        let canon_root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
        let canon_cand = candidate.canonicalize().unwrap_or_else(|_| candidate.clone());
        if !canon_cand.starts_with(&canon_root) {
            return None;
        }
        return Url::from_file_path(canon_cand).ok();
    }
    Url::from_file_path(candidate.canonicalize().unwrap_or(candidate)).ok()
}

fn resolve_external_module(
    name: &str,
    doc_path: Option<&Path>,
    workspace_root: Option<&Path>,
) -> Option<Url> {
    let doc_file = doc_path?;
    let doc_dir = doc_file.parent()?;
    let mut bases = vec![doc_dir.to_path_buf()];
    if let Some(stem) = doc_file.file_stem().and_then(|s| s.to_str())
        && stem != "mod"
        && stem != "lib"
        && stem != "main"
    {
        bases.push(doc_dir.join(stem));
    }
    if let Some(root) = workspace_root {
        bases.push(root.join("src"));
        bases.push(root.to_path_buf());
    }
    for base in bases {
        for candidate in [base.join(format!("{name}.vr")), base.join(name).join("mod.vr")] {
            if candidate.is_file() {
                return Url::from_file_path(candidate.canonicalize().unwrap_or(candidate)).ok();
            }
        }
    }
    None
}

fn resolve_module_path(
    path: &verum_ast::Path,
    doc_dir: Option<&Path>,
    workspace_root: Option<&Path>,
) -> Option<Url> {
    let mut segments: Vec<&str> = Vec::new();
    let mut leading_super: usize = 0;
    let mut anchored_cog = false;
    let mut anchored_relative = false;

    for seg in &path.segments {
        match seg {
            PathSegment::Cog => anchored_cog = true,
            PathSegment::Relative | PathSegment::SelfValue => anchored_relative = true,
            PathSegment::Super => leading_super += 1,
            PathSegment::Name(ident) => segments.push(ident.as_str()),
        }
    }

    if segments.is_empty() {
        return None;
    }

    let mut search_bases: Vec<PathBuf> = Vec::new();
    if leading_super > 0 {
        if let Some(mut dir) = doc_dir.map(Path::to_path_buf) {
            for _ in 0..leading_super {
                if let Some(parent) = dir.parent() {
                    dir = parent.to_path_buf();
                }
            }
            search_bases.push(dir);
        }
    } else if anchored_cog {
        if let Some(root) = workspace_root {
            search_bases.push(root.join("src"));
            search_bases.push(root.to_path_buf());
        }
        if let Some(dir) = doc_dir {
            search_bases.push(dir.to_path_buf());
        }
    } else if anchored_relative {
        if let Some(dir) = doc_dir {
            search_bases.push(dir.to_path_buf());
        }
    } else {
        if let Some(dir) = doc_dir {
            search_bases.push(dir.to_path_buf());
        }
        if let Some(root) = workspace_root {
            search_bases.push(root.join("src"));
            search_bases.push(root.to_path_buf());
        }
    }

    // Try full path first (`mount foo.bar;` -> `foo/bar.vr` or `foo/bar/mod.vr`),
    // then strip the trailing item segment (`mount foo.bar.Helper;` -> `foo/bar.vr`).
    let slice_lengths: Vec<usize> = if segments.len() >= 2 {
        vec![segments.len(), segments.len() - 1]
    } else {
        vec![segments.len()]
    };

    for base in &search_bases {
        for &len in &slice_lengths {
            let sub = &segments[..len];
            let mut joined = base.clone();
            for s in sub {
                joined.push(s);
            }
            let as_file = joined.with_extension("vr");
            if as_file.is_file() {
                return Url::from_file_path(as_file.canonicalize().unwrap_or(as_file)).ok();
            }
            let as_mod = joined.join("mod.vr");
            if as_mod.is_file() {
                return Url::from_file_path(as_mod.canonicalize().unwrap_or(as_mod)).ok();
            }
        }
    }

    None
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::FileId;

    #[test]
    fn document_link_resolves_local_mount_nested_mount_and_external_module() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("math")).unwrap();
        let vec_file = root.join("math/vec.vr");
        let helpers_file = root.join("helpers.vr");
        let main_file = root.join("main.vr");

        std::fs::write(&vec_file, "public fn dot() -> Int { 0 }\n").unwrap();
        std::fs::write(&helpers_file, "public fn assist() -> Int { 1 }\n").unwrap();

        // Include a Unicode comment on the mount line to verify UTF-16 ranges!
        let main_src = "/* λ → ≃ */ mount math.vec.dot;\nmount math.vec.{dot};\nmodule helpers;\nfn main() {}\n";
        std::fs::write(&main_file, main_src).unwrap();

        let doc = DocumentState::new(main_src.to_string(), 1, FileId::new(1));
        let main_uri = Url::from_file_path(&main_file).unwrap();
        let links = document_links(&doc, &main_uri, Some(root))
            .expect("expected resolved document links");

        assert_eq!(links.len(), 3, "expected 3 resolved links: {links:?}");

        let expected_vec = Url::from_file_path(vec_file.canonicalize().unwrap()).unwrap();
        let expected_helpers = Url::from_file_path(helpers_file.canonicalize().unwrap()).unwrap();

        // Link 0: `mount math.vec.dot;` after `/* λ → ≃ */ ` (12 UTF-16 code units, 18 UTF-8 bytes)
        assert_eq!(links[0].target.as_ref(), Some(&expected_vec));
        assert_eq!(links[0].range.start.line, 0);
        // `/* λ → ≃ */ mount ` is 18 UTF-16 code units -> `math.vec.dot` starts at col 18
        assert_eq!(
            links[0].range.start.character, 18,
            "mount link start must be UTF-16 column 18, not UTF-8 byte 24: {:?}",
            links[0].range
        );

        // Link 1: `mount math.vec.{dot};`
        assert_eq!(links[1].target.as_ref(), Some(&expected_vec));
        assert_eq!(links[1].range.start.line, 1);

        // Link 2: `module helpers;`
        assert_eq!(links[2].target.as_ref(), Some(&expected_helpers));
        assert_eq!(links[2].range.start.line, 2);
    }

    #[test]
    fn document_link_omits_unresolvable_targets_instead_of_emitting_dead_none_links() {
        let dir = tempfile::tempdir().unwrap();
        let main_file = dir.path().join("main.vr");
        let main_src = "mount nonexistent.module.Item;\nfn main() {}\n";
        std::fs::write(&main_file, main_src).unwrap();

        let doc = DocumentState::new(main_src.to_string(), 1, FileId::new(1));
        let main_uri = Url::from_file_path(&main_file).unwrap();
        let links = document_links(&doc, &main_uri, Some(dir.path()));
        assert!(
            links.is_none(),
            "unresolved mounts must not produce dead target: None links when resolve_provider is false"
        );
    }
}
