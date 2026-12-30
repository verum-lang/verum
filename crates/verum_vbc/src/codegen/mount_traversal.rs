//! Traverse direct mounts in depth-first declaration order. A file and an
//! inline scope have independent identities. Mark each when selected, before
//! scheduling its children, so cycles and diamonds cannot multiply the work.

use super::{
    CodegenError, CodegenErrorKind, CodegenResult, MountedSourceFiles, VbcCodegen, mount_cost,
};
use verum_ast::{ItemKind, Module, decl::TypeDeclBody, ty::PathSegment};
use verum_common::{List, Maybe, Set, Text};

/// Limits simultaneously suspended scans, independently of the total number
/// of files. A hit is a compilation error, never a shortened dependency graph.
const MAX_ACTIVE_SCANS: usize = 4096;

enum Request {
    File(Text),
    Provider(Text),
    Glob(Text),
}

enum ScanSource<'a> {
    Supplied(&'a Module),
    Dependency(std::path::PathBuf),
}

struct Scan {
    path: Text,
    owner: Text,
    requests: List<Request>,
    files: List<Text>,
    next_file: usize,
    /// Roots have their own pass. Inline scopes contribute only their mounts.
    dependency: Maybe<std::path::PathBuf>,
    span: verum_ast::Span,
    file_id: verum_ast::FileId,
}

impl VbcCodegen {
    fn mount_requests(&self, module: &Module, root_owner: &str) -> List<Request> {
        let mut requests = List::new();
        // Only an absolute nominal head rooted at the source manifest
        // names a provider. This edge grants no lexical import.
        let owner_path = |target: &verum_ast::Type| {
            use verum_ast::ty::TypeKind;
            let base = match &target.kind {
                TypeKind::Generic { base, .. } => &base.kind,
                kind => kind,
            };
            let TypeKind::Path(path) = base else {
                return None;
            };
            if root_owner.is_empty()
                || path.segments.len() < 2
                || !path
                    .segments
                    .iter()
                    .all(|part| matches!(part, PathSegment::Name(_)))
            {
                return None;
            }
            let written = Self::format_type_path(path);
            let (owner, _) = written.rsplit_once('.')?;
            if owner != root_owner
                && !owner
                    .strip_prefix(root_owner)
                    .is_some_and(|suffix| suffix.starts_with('.'))
            {
                return None;
            }
            Some(owner.split('.').map(str::to_owned).collect())
        };
        for item in module.items.iter() {
            // Honour the per-item @cfg gate. A `mount` whose attribute
            // doesn't match the current TargetConfig must not pull its
            // file into the build, otherwise platform-cfg type
            // declarations from the wrong target end up in the unified
            // type table and the global type-table consistency check
            // (#170) reports them as collisions with the matching
            // platform's declarations.
            if !self.should_compile_item(item) {
                continue;
            }
            let (paths, mount) = match &item.kind {
                ItemKind::Mount(mount) => (
                    Self::extract_mount_file_paths(&mount.tree, &[]),
                    Some(mount),
                ),
                ItemKind::Type(decl) => {
                    let TypeDeclBody::Alias(target) = &decl.body else {
                        continue;
                    };
                    (owner_path(target).into_iter().collect(), None)
                }
                ItemKind::Context(decl) => {
                    // Mirror the ordinary inputs and result consumed by
                    // protocol_member_signature for each structural method.
                    let paths = decl
                        .methods
                        .iter()
                        .filter(|method| self.cfg_evaluator.should_include(&method.attributes))
                        .flat_map(|method| {
                            method
                                .params
                                .iter()
                                .filter_map(|p| match &p.kind {
                                    verum_ast::FunctionParamKind::Regular { ty, .. } => Some(ty),
                                    _ => None,
                                })
                                .chain(method.return_type.iter())
                        })
                        .filter_map(owner_path)
                        .collect();
                    (paths, None)
                }
                _ => continue,
            };

            for path in paths {
                let written = Text::from(path.join("."));
                requests.push(if mount.is_some() {
                    Request::File(written)
                } else {
                    Request::Provider(written)
                });
            }
            if let Some(decl) = mount {
                for path in Self::extract_glob_mount_paths(&decl.tree) {
                    requests.push(Request::Glob(path.join(".").into()));
                }
            }
        }
        requests.reverse();
        requests
    }

    fn begin_mount_scan(
        &self,
        source: ScanSource<'_>,
        path: &str,
        imported: &mut MountedSourceFiles<'_>,
        root: &str,
    ) -> CodegenResult<Scan> {
        let (module, parent, dependency) = match source {
            ScanSource::Supplied(entry) => (entry, imported.parent_for(path), None),
            ScanSource::Dependency(key) => {
                let parent = imported.parent_for_key(&key);
                imported.prepare(path, &key)?;
                let Some(std::borrow::Cow::Owned(module)) = imported.parsed.get(&key) else {
                    return Err(CodegenError::internal(format!(
                        "entry scheduled as mounted dependency: {path}"
                    )));
                };
                if let Some(owner) = &parent {
                    let name = Self::source_file_module_path(owner, std::path::Path::new(path), module);
                    imported.owners.insert(module.file_id, name);
                }
                (module, parent, Some(key))
            }
        };
        let selected = match imported.owners.get(&module.file_id) {
            Some(owner) => self.selected_source_owner(module, owner)?,
            None => self.selected_source_module(module, &self.config.module_name)?,
        };
        let owner = imported
            .owners
            .get(&module.file_id)
            .cloned()
            .or_else(|| {
                parent.map(|parent| {
                    Self::source_file_module_path(&parent, std::path::Path::new(path), module)
                })
            })
            .unwrap_or_else(|| self.source_file_owner(module, &self.config.module_name));
        Ok(Scan {
            path: path.into(),
            owner: owner.into(),
            requests: if selected {
                self.mount_requests(module, root)
            } else {
                List::new()
            },
            files: List::new(),
            next_file: 0,
            dependency,
            span: module.span,
            file_id: module.file_id,
        })
    }

    pub(super) fn visit_mounts(
        &mut self,
        module: Maybe<&Module>,
        source: &str,
        core_root: &str,
        visited: &mut Set<Text>,
        imported: &mut MountedSourceFiles<'_>,
    ) -> CodegenResult<verum_ast::FileId> {
        let root = imported
            .root
            .as_ref()
            .map(|(_, owner)| Text::from(owner.as_str()))
            .unwrap_or_default();
        let mut active = List::new();
        let first = mount_cost::discover_start();
        let input = match module {
            Some(entry) => ScanSource::Supplied(entry),
            None => ScanSource::Dependency(imported.identity(source)?),
        };
        let entry = self.begin_mount_scan(input, source, imported, &root)?;
        let (file_id, span) = (entry.file_id, entry.span);
        active.push(entry);
        mount_cost::add_discover(first);
        while let Some(scan) = active.last_mut() {
            // Inline declarations take effect *at* the glob. Ordinary files
            // wait until all direct edges in their parent have been claimed.
            let started = mount_cost::discover_start();
            let mut child = None;
            while let Some(request) = scan.requests.pop() {
                let (Request::File(written) | Request::Glob(written) | Request::Provider(written)) =
                    &request;
                let selected = self.select_source_mount_path(written, &scan.owner);
                let path = selected
                    .as_str()
                    .split('.')
                    .filter(|part| !part.is_empty())
                    .map(str::to_owned)
                    .collect::<List<_>>();
                let Some((dir, candidates)) = Self::module_path_to_source_candidates(
                    path.as_slice(),
                    &scan.path,
                    core_root,
                    &root,
                ) else {
                    continue;
                };
                if matches!(request, Request::Glob(_)) {
                    if imported.filesystem.canonicalize(&dir).is_some() && dir.is_dir() {
                        for file in imported.filesystem.walk_vr_files(&dir).iter() {
                            if let Some(identity) = imported.filesystem.canonicalize(file)
                                && visited.insert(identity.into())
                            {
                                scan.files.push(file.as_str().into());
                            }
                        }
                    } else if let Some((inline, file)) = self.resolve_inline_module_glob(
                        path.as_slice(),
                        &scan.path,
                        core_root,
                        imported,
                        &scan.owner,
                    )? {
                        child = Some(self.begin_mount_scan(
                            ScanSource::Supplied(&inline), &file, imported, &root,
                        )?);
                        break;
                    }
                } else {
                    for file in candidates {
                        let Some(identity) = imported.filesystem.canonicalize(&file) else {
                            continue;
                        };
                        if visited.insert(identity.into()) {
                            if matches!(request, Request::Provider(_)) {
                                imported.qualified_sources.push(file.into());
                            } else {
                                scan.files.push(file.into());
                            }
                        }
                        // An already visited file still wins over later candidates.
                        break;
                    }
                }
            }
            mount_cost::add_discover(started);
            if child.is_none() {
                while let Some(file) = scan.files.get(scan.next_file) {
                    scan.next_file += 1;
                    let key = imported.identity(file)?;
                    if !imported.selected_canonical(&key, &self.cfg_evaluator)? {
                        continue;
                    }
                    let started = mount_cost::discover_start();
                    let next = self.begin_mount_scan(
                        ScanSource::Dependency(key), file, imported, &root,
                    )?;
                    mount_cost::add_discover(started);
                    child = Some(next);
                    break;
                }
            }
            if let Some(next) = child {
                if active.len() >= MAX_ACTIVE_SCANS {
                    return Err(CodegenError::with_span(
                        CodegenErrorKind::InvalidSourceMount(vec![format!(
                            "source mount exceeds {MAX_ACTIVE_SCANS} active modules at '{}'",
                            next.owner
                        )]),
                        span,
                    ));
                }
                active.push(next);
            } else if let Some(key) = active.pop().and_then(|frame| frame.dependency) {
                let Some(std::borrow::Cow::Owned(dep)) = imported.parsed.get_mut(&key) else {
                    return Err(CodegenError::internal("missing source at the end of mount traversal"));
                };
                verum_ast::prelude::inject_implicit_prelude_mount(dep);
                imported.order.push(key);
            }
        }
        Ok(file_id)
    }
    /// Resolve a file or nested inline module using its actual declaration
    /// owner. A containing file is evidence for an inline path, never a reason
    /// to traverse the file's parent directory.
    #[cfg(feature = "codegen")]
    fn resolve_inline_module_glob(
        &mut self,
        module_path: &[String],
        source_path: &str,
        core_root: &str,
        imported: &mut MountedSourceFiles,
        consumer: &str,
    ) -> CodegenResult<Maybe<(Module, Text)>> {
        let root_owner = imported
            .root
            .as_ref()
            .map(|(_, owner)| owner.clone())
            .unwrap_or_default();
        let Some((_, candidates)) = Self::module_path_to_source_candidates(
            module_path,
            source_path,
            core_root,
            &root_owner,
        ) else {
            return Ok(None);
        };
        let written = module_path.join(".");
        let target = if root_owner.is_empty()
            || written == root_owner
            || written.starts_with(&format!("{root_owner}."))
        {
            written
        } else {
            format!("{root_owner}.{written}")
        };
        for candidate in candidates {
            let Some(key) = imported.filesystem.canonicalize(&candidate) else {
                continue;
            };
            let key = std::path::PathBuf::from(key);
            if !imported.selected_canonical(&key, &self.cfg_evaluator)? {
                return Ok(None);
            }
            imported.prepare(&candidate, &key)?;
            let parent = imported
                .parent_for_key(&key)
                .unwrap_or_else(|| root_owner.clone());
            let parent_module = &imported.parsed[&key];
            let mut owner = Self::source_file_module_path(
                &parent,
                std::path::Path::new(&candidate),
                parent_module,
            );
            if !self.selected_source_owner(parent_module, &owner)? {
                return Ok(None);
            }
            if target == owner {
                // The ordinary file pass already queued this exact module.
                return Ok(None);
            }
            let Some(remaining) = target.strip_prefix(&format!("{owner}.")) else {
                continue;
            };
            let mut items = parent_module.items.as_slice();
            for segment in remaining.split('.') {
                let Some(item) = items.iter().find(|item|
                    matches!(&item.kind, ItemKind::Module(module) if module.name.name == segment))
                else { return Ok(None) };
                if !self.should_compile_item(item) {
                    return Ok(None);
                }
                let ItemKind::Module(module) = &item.kind else {
                    unreachable!()
                };
                if !module
                    .visibility
                    .resolve_declared_scope(&owner)
                    .is_ok_and(|policy| policy.visible_from(owner.split('.'), consumer.split('.')))
                {
                    return Err(CodegenError::with_span(
                        CodegenErrorKind::InvalidSourceMount(vec![format!(
                            "module `{owner}.{segment}` is inaccessible from `{consumer}`"
                        )]),
                        item.span,
                    ));
                }
                let Some(children) = &module.items else {
                    return Ok(None);
                };
                owner = crate::module::qualify_module_name(&owner, segment);
                items = children.as_slice();
            }
            if !imported.inline_globs.insert(owner.clone().into()) {
                return Ok(None);
            }
            self.source_module_owners.declare(&owner);
            self.collect_callable_exports(&owner, items);
            let mounts = items
                .iter()
                .filter(|item| matches!(&item.kind, ItemKind::Mount(_)))
                .cloned()
                .collect();
            let span = parent_module.span;
            let id = imported.register()?;
            imported.owners.insert(id, owner);
            let synthetic = verum_ast::Module::new(mounts, id, span);
            return Ok(Some((synthetic, candidate.into())));
        }
        Ok(None)
    }
}
