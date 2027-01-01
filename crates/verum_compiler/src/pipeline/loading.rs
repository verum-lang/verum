//! Stdlib + project + cog module discovery, parsing, and loading.
//!
//! Extracted from `pipeline.rs` (#106 Phase 13). Houses the
//! module-graph plumbing that populates `self.modules` /
//! `self.project_modules` before semantic analysis runs.
//!
//! Methods:
//!
//!  * `load_stdlib_modules` — primary entry; two-tier-cached
//!  stdlib loader (registry cache → module cache → cold parse).
//!  Called once per `Compiler` lifecycle before any user code.
//!  * `load_external_cog_modules` — pulls modules from
//!  externally-registered cogs (verum-add deps,
//!  `dependencies` in script-mode frontmatter).
//!  * `load_project_modules` — discovers + parses sibling .vr
//!  files in multi-file projects (cross-file `mount foo.bar`
//!  resolution).
//!  * `discover_source_files` — directory walker.
//!  * `extract_all_exports` — module → ExportTable conversion.
//!  * `discover_stdlib_files` + `discover_stdlib_files_recursive`
//!  — embedded-stdlib unpacking helpers.
//!  * `parse_module_file` — source module parser
//!  (with diagnostic emission).
//!  * `parse_and_register` — atomic parse + register-with-session
//!  for general-purpose use.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

use anyhow::{Context as _, Result};
use tracing::{debug, info};

use verum_ast::{FileId, Module, decl::ItemKind};
use verum_common::{List, Map, Text};
use verum_diagnostics::DiagnosticBuilder;
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, extract_exports_from_module, resolve_glob_reexports,
    resolve_specific_reexport_kinds,
};
use crate::session::{ProjectLocation, ScriptManifest, ScriptProjectInputs};


use super::{
    BuildMode, CompilationPipeline, global_stdlib_registry_cache, should_parse_as_script,
};

/// The compiler and the script cache must agree on *which* files belong
/// to the compilation, even when all previously loaded bytes still exist.
#[derive(Default)]
struct ProjectInputs {
    root: PathBuf,
    files: List<PathBuf>,
}

impl ScriptManifest {
    fn capture(path: &Path, observed: Option<&str>) -> Result<Arc<Self>> {
        let read;
        let bytes = if let Some(text) = observed {
            text.as_bytes()
        } else {
            read = std::fs::read(path).with_context(|| format!("Failed to read {}", path.display()))?;
            &read
        };
        // The CLI has already parsed its policy with the feature overrides.
        // The linker uses a different schema. Keep its error for native mode.
        let config: Result<crate::linker_config::ProjectConfig, Text> = std::str::from_utf8(bytes)
            .map_err(|error| Text::from(error.to_string()))
            .and_then(|text| toml::from_str(text).map_err(|error| Text::from(error.to_string())));
        let root = path.parent().context("missing project manifest directory")?;
        Ok(Arc::new(Self {
            path: path.to_owned(),
            digest: blake3::hash(bytes),
            prefix: CompilationPipeline::project_prefix(root, config.as_ref().ok()).into(),
            config,
        }))
    }

    pub(super) fn root(&self) -> &Path {
        self.path.parent().expect("project manifest has a directory")
    }
}

impl ProjectLocation {
    /// Only the caller knows whether this is an anonymous source buffer.
    pub fn anonymous(identity: &Path) -> Self {
        Self { directory: None, manifest: None, boundary: None, identity: identity.to_owned() }
    }

    /// Manifest owning the invocation path, before following the entry symlink.
    pub fn policy_manifest(&self) -> Option<&Path> {
        let path = self.manifest.as_deref()?;
        CompilationPipeline::owns_source_dir(path.parent()?, self.directory.as_deref()?)
            .then_some(path)
    }

    /// The declaration owner was selected alongside the invocation policy,
    /// before either manifest was read.
    pub fn declaration_manifest(&self) -> Option<&Path> {
        let path = self.boundary.as_deref()?;
        CompilationPipeline::owns_source_dir(path.parent()?, self.identity.parent()?)
            .then_some(path)
    }

    /// A nested example may be outside the package's source tree. The package
    /// still bounds relative import lookup even when it contributes no policy.
    pub fn lookup_boundary(&self) -> Option<&Path> {
        self.boundary.as_deref()?.parent()
    }

    /// Use the exact entry identity and policy text observed by the CLI.
    /// Compilation repeats sibling enumeration but must retain this selection,
    /// including a missing manifest or a distinct physical declaration owner.
    pub fn script_inputs(
        self,
        policy: Option<&str>,
    ) -> Result<ScriptProjectInputs> {
        let invocation = match self.manifest.as_deref() {
            Some(path) if self.policy_manifest().is_some() => Some(ScriptManifest::capture(path, policy)?),
            // An unreadable distant workspace did not apply a language policy.
            Some(path) => ScriptManifest::capture(path, None).ok(),
            None => None,
        };
        let owner = match self.declaration_manifest() {
            Some(path) if invocation.as_deref().is_some_and(|pkg| pkg.path == path) => invocation.clone(),
            Some(path) => Some(ScriptManifest::capture(path, None)?),
            None => None,
        };
        let inputs = CompilationPipeline::project_inputs(
            &self, true, false, Some(&self.identity), invocation.as_deref(),
        )?;
        Ok(ScriptProjectInputs {
            membership: inputs.membership(),
            has_siblings: !inputs.files.is_empty(),
            location: self,
            invocation,
            owner,
        })
    }
}

impl ProjectInputs {
    fn membership(&self) -> blake3::Hash {
        let mut digest = blake3::Hasher::new();
        digest.update(b"verum-project-membership-v1");
        for path in &self.files {
            let bytes = path.as_os_str().as_encoded_bytes();
            digest.update(&(bytes.len() as u64).to_le_bytes());
            digest.update(bytes);
        }
        digest.finalize()
    }
}

impl<'s> CompilationPipeline<'s> {
    // ========================================================================
    // STDLIB MODULE LOADING
    // ========================================================================

    /// Load and parse all stdlib modules into self.modules.
    ///
    /// This enables cross-file imports from std.* modules.
    /// Must be called before processing user modules.
    ///
    /// Archive metadata may reuse the process-level registry. Selected source
    /// modules are parsed in this session so their file identities remain local.
    pub(super) fn load_stdlib_modules(&mut self) -> Result<()> {
        self.load_stdlib_modules_scoped(None)
    }

    /// Load the selected source root, or project embedded archive modules in
    /// `scope` (the user's mount closure plus the implicit prelude, computed by
    /// [`crate::stdlib_reachability::compute_reachable_stdlib_modules`]).
    /// Source roots retain their own module roster; the embedded graph does not
    /// define the contents of an independently selected source tree.
    ///
    /// STDLIB-LOAD-COST-1.  The pipeline's established shape is *load
    /// everything, then prune*: `run_check_only` builds the whole registry
    /// and calls `register_modules_for_cross_file_resolution_filtered`
    /// afterwards, `run_full_compilation` calls
    /// `clear_non_compilable_stdlib_modules` afterwards.  Pruning after the
    /// fact frees nothing that was not already allocated — peak memory,
    /// which is what decides whether N compilers fit on a machine, is set
    /// by the load, not by what survives it.  Measured on an EMPTY file:
    /// 8 MB before the pipeline runs, 721 MB by the time the parser
    /// reports a syntax error, 1059 MB at the end of typecheck.
    ///
    /// Passing the scope IN turns "build 2560 modules, keep 40" into
    /// "build 40".  `None` keeps the unscoped behaviour, and is what every
    /// caller without a parsed user module still passes.
    ///
    /// Two escape hatches, both pre-existing in spirit: `VERUM_FULL_STDLIB=1`
    /// (already the documented "give me every stdlib module up front" gate)
    /// and `VERUM_NO_STDLIB_SCOPE=1` as the A/B kill switch for this change
    /// alone.
    pub(super) fn load_stdlib_modules_scoped(
        &mut self,
        scope: Option<&std::collections::HashSet<String>>,
    ) -> Result<()> {
        let scope = if scope.is_some()
            && (!self.stdlib_metadata.is_embedded()
                || std::env::var_os("VERUM_NO_STDLIB_SCOPE").is_some()
                || std::env::var_os("VERUM_FULL_STDLIB").is_some())
        {
            None
        } else {
            scope
        };
        let start = Instant::now();
        debug!("load_stdlib_modules called");
        let trace = std::env::var("VERUM_TRACE_PHASES").is_ok();
        if trace {
            eprintln!("[phase] load_stdlib_modules: enter");
        }

        // T2-extended single-path: typecheck consumes embedded
        // CoreMetadata directly, but `mount` resolution still needs
        // a populated `ModuleRegistry` to walk stdlib paths
        // (`mount core.base.{Maybe}` looks up `core.base` in the
        // registry, not in CoreMetadata).
        //
        // The earlier skip-on-metadata-present early-return left
        // the registry empty, so any user-code mount of a stdlib
        // submodule resolved as `module not found` despite the
        // typechecker having full type info.
        //
        // Archive projections can reuse the process-level registry below.
        // Selected sources must instead be admitted into the current session.

        // The process cache belongs to the embedded archive. A source tree
        // has session-local FileIds and an injected archive can have a
        // different set of declarations, even when there is no source root.
        let selected_source = self.stdlib_source_root();
        if selected_source.is_none()
            && self.stdlib_metadata.is_embedded()
            && self.session.module_registry().read().is_empty()
        {
            let cache = global_stdlib_registry_cache();
            let guard = cache.read().unwrap_or_else(|poisoned| {
                tracing::warn!("stdlib registry cache RwLock poisoned, recovering");
                poisoned.into_inner()
            });
            if let Some(ref cached_registry) = *guard {
                let cloned = cached_registry.deep_clone();
                let module_count = cloned.len();

                // Replace the session's registry with the cloned one
                {
                    let registry_shared = self.session.module_registry();
                    let mut session_registry = registry_shared.write();
                    *session_registry = cloned;
                }

                // Also populate the local modules map from the registry.
                // Sort by module path before iterating: ModuleRegistry.modules
                // is Map (HashMap-backed via verum_common::Map), so raw
                // iteration order leaks Rust's per-process random hasher
                // seed into downstream codegen, producing non-deterministic
                // bytecode (see #143). Path-sorted iteration is stable
                // across runs.
                let session_registry = self.session.module_registry();
                let reg = session_registry.read();
                let mut entries: Vec<(String, Arc<verum_ast::Module>)> = reg
                    .all_modules()
                    .map(|(_id, info)| (info.path.to_string(), Arc::new(info.ast.clone())))
                    .collect();
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                for (path_str, ast_arc) in entries {
                    self.modules.insert(Text::from(path_str), ast_arc);
                }
                drop(reg);

                let elapsed = start.elapsed();
                info!(
                    "Loaded {} stdlib module(s) from registry cache in {:.2}ms",
                    module_count,
                    elapsed.as_secs_f64() * 1000.0
                );
                if trace {
                    eprintln!(
                        "[phase] load_stdlib_modules: registry cache HIT {} modules in {:.2}ms",
                        module_count,
                        elapsed.as_secs_f64() * 1000.0
                    );
                }
                return Ok(());
            }
        }
        if trace {
            // NOT "about to parse stdlib from source", which is what this
            // line used to say and what a reader then spends an hour
            // chasing.  A miss here means only that the IN-MEMORY registry
            // cache is cold.  What follows on the Normal path is
            // `load_stdlib_from_embedded` — a decode of the baked archive,
            // no .vr file opened.  Source parsing happens only under
            // StdlibBootstrap or an explicit `VERUM_STDLIB_PATH`, and the
            // next line says which one ran.
            eprintln!(
                "[phase] load_stdlib_modules: in-memory registry cache MISS \
                 (embedded archive on the Normal path; source only under \
                 StdlibBootstrap / VERUM_STDLIB_PATH)"
            );
        }

        // ARCHITECTURE: Normal builds use the embedded precompiled
        // stdlib archive (`target/precompiled-stdlib/runtime.vbca` baked
        // into the binary at build time) as the SINGLE source of stdlib
        // types, functions, and constants.  Source-driven filesystem
        // loading is the StdlibBootstrap mode only (used to *produce*
        // the archive).  Routing user-facing builds through filesystem
        // creates an asymmetry vs `compile_ast_to_vbc`'s archive-only
        // codegen path: typecheck would see one stdlib snapshot while
        // codegen consults another, and any mismatch surfaces as
        // `UndefinedVariable` at the use site after typecheck succeeds.
        //
        // `VERUM_STDLIB_PATH` retains its escape-hatch role for
        // explicit out-of-tree experimentation; without it, Normal mode
        // exclusively populates the registry from
        // `load_stdlib_from_embedded` (CoreMetadata-driven, ~2 ms).
        let Some(stdlib_path) = selected_source else {
            return self.load_stdlib_from_embedded(scope);
        };

        if !stdlib_path.exists() {
            debug!("Stdlib directory not found at {:?}, skipping", stdlib_path);
            return Ok(());
        }

        // Source registries contain session-owned FileIds and cannot be loaded
        // from a cross-session disk cache. Read only the selected source files;
        // a cache-key walk here has no consumer and repeats all source I/O.
        debug!("Loading selected stdlib sources into the current session");
        if trace {
            eprintln!("[phase] load_stdlib_modules: SOURCE LOAD starting");
        }

        use rayon::prelude::*;
        let files = self.discover_stdlib_files(&stdlib_path)?;
        let mut files: List<_> = files.into_iter().map(|file| {
            (Text::from(Self::stdlib_source_owner(&stdlib_path, &file).to_string()), file)
        }).collect();
        files.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        info!("Parsing {} selected stdlib modules", files.len());

        // Each job reads its source once. Assign session FileIds in lexical
        // order so scheduling cannot change spans or the first diagnostic.
        let observed: Vec<_> = files.par_iter().map(|(owner, path)| {
            std::fs::read_to_string(path)
                .with_context(|| format!("reading stdlib module {owner} at {}", path.display()))
        }).collect();
        let inputs: List<_> = files.into_iter().zip(observed).map(|((owner, path), source)| {
            let source = source?;
            let id = self.session.load_file_snapshot(&path, Some(&source))?;
            Ok((owner, path, id, Text::from(source)))
        }).collect::<Result<_>>()?;

        let evaluator = self.session.cfg_evaluator();
        let derive = self.session.language_features().meta.derive;
        let parsed: Vec<_> = inputs.par_iter().map(|(owner, path, id, source)| {
            Self::parse_module_file(owner, source.as_str(), *id, evaluator, derive)
                .with_context(|| format!("preparing stdlib module {owner} at {}", path.display()))
        }).collect();
        let modules: List<Module> = parsed.into_iter().collect::<Result<_>>()?;

        for ((module_path_str, _, _, source_text), module) in inputs.into_iter().zip(modules) {
            if self.modules.contains_key(&module_path_str) {
                continue;
            }

            let item_count = module.items.len();
            let module_path = ModulePath::from_str(module_path_str.as_str());
            let module_registry = self.session.module_registry();
            let module_id = module_registry.read().allocate_id();

            let mut module_info = ModuleInfo::new(
                module_id,
                module_path.clone(),
                module.clone(),
                module.file_id,
                source_text,
            );

            match extract_exports_from_module(&module, module_id, &module_path) {
                Ok(export_table) => {
                    let export_count = export_table.len();
                    module_info.exports = export_table;
                    debug!(
                        "{} has {} items, {} exports",
                        module_path_str.as_str(),
                        item_count,
                        export_count
                    );
                }
                Err(e) => {
                    debug!(
                        "Failed to extract exports from {}: {:?}",
                        module_path_str.as_str(),
                        e
                    );
                }
            }

            module_registry.write().register(module_info);
            self.register_inline_modules(&module, &module_path)?;
            self.modules.insert(module_path_str, Arc::new(module));
        }

        // After all modules are loaded, resolve re-exports in two phases:
        //

        // Phase 1: Resolve ExportKind for specific item re-exports FIRST
        // This handles `public import path.{Item1, Item2}` where the kind was
        // defaulted to Type during initial extraction. Now we look up the actual
        // kind from the source module (e.g., Some is a Function, not a Type).
        //

        // Phase 2: Resolve glob re-exports SECOND
        // This processes `public import path.*` statements, copying exports from
        // source modules. By running this AFTER specific kind resolution, the
        // glob copies will get the correct ExportKind values.
        {
            let module_registry = self.session.module_registry();
            let mut guard = module_registry.write();

            // Phase 1: Specific item re-exports (updates ExportKind)
            match resolve_specific_reexport_kinds(&mut guard) {
                Ok(updated_count) => {
                    debug!("Updated {} re-export kinds", updated_count);
                }
                Err(e) => {
                    debug!("Failed to resolve re-export kinds: {:?}", e);
                }
            }

            // Phase 2: Glob re-exports (copies exports with correct kinds)
            // Run in a loop to handle transitive/chained glob re-exports
            // (e.g., runtime/time.vr -> runtime/mod.vr -> mod.vr)
            let mut iteration = 0;
            loop {
                iteration += 1;
                match resolve_glob_reexports(&mut guard) {
                    Ok(resolved_count) => {
                        debug!(
                            "Glob re-export iteration {}: resolved {} exports",
                            iteration, resolved_count
                        );
                        if resolved_count == 0 || iteration >= 10 {
                            break;
                        }
                    }
                    Err(e) => {
                        debug!("Failed to resolve glob re-exports: {:?}", e);
                        break;
                    }
                }
            }
        }

        let elapsed = start.elapsed();
        let stdlib_count = self
            .modules
            .iter()
            .filter(|(k, _)| k.as_str().starts_with("core"))
            .count();
        let registry_count = self.session.module_registry().read().len();
        info!(
            "Loaded {} stdlib module(s) ({} registered) in {:.2}ms",
            stdlib_count,
            registry_count,
            elapsed.as_secs_f64() * 1000.0
        );
        if trace {
            eprintln!(
                "[phase] load_stdlib_modules: SOURCE-PARSED {} modules in {:.2}ms",
                stdlib_count,
                elapsed.as_secs_f64() * 1000.0
            );
        }

        Ok(())
    }

    /// Load project modules from the input file's directory.
    ///
    /// Inventory the source cogs supplied by the session. Checking and
    /// execution consume the same source roots and module identities.
    pub(super) fn external_cog_sources(&self) -> Result<List<(Text, PathBuf)>> {
        let Some(resolver) = self.session.cog_resolver() else {
            return Ok(List::new());
        };
        let mut names = resolver.cog_names();
        names.sort_by(|a, b| a.as_str().cmp(b.as_str()));
        let mut sources = List::new();
        let mut paths: Map<Text, PathBuf> = Map::new();
        for name in names {
            if resolver.is_vbca(name.as_str()) {
                continue;
            }
            let location = resolver
                .get_cog_location(name.as_str())
                .expect("name came from the resolver");
            let root = location.source_root().canonicalize().with_context(|| {
                format!(
                    "Cannot read source root for cog '{}' at {}",
                    name,
                    location.root_path.display()
                )
            })?;
            let mut files = List::new();
            let package = location.root_path.canonicalize()?;
            Self::discover_source_files(&root, &package, None, &mut files)?;
            anyhow::ensure!(
                !files.is_empty(),
                "Source cog '{}' at {} contains no .vr files",
                name,
                root.display()
            );
            for file in files {
                let path: Text = Self::source_module_path_for(&root, name.as_str(), &file).into();
                if let Some(previous) = paths.get(&path) {
                    anyhow::bail!(
                        "E_MODULE_PATH_COLLISION: module '{}' resolves to {} and {}",
                        path,
                        previous.display(),
                        file.display()
                    );
                }
                paths.insert(path.clone(), file.clone());
                sources.push((path, file));
            }
        }
        Ok(sources)
    }

    /// Load registered source dependencies through the ordinary module registry.
    /// Package errors are compilation errors; no successful partial load.
    pub(super) fn load_external_cog_modules(&mut self) -> Result<()> {
        let sources = self.external_cog_sources()?;
        if sources.is_empty() {
            return Ok(());
        }
        for (module_path_str, file_path) in sources {
            if let Some(existing) = self.modules.get(&module_path_str) {
                let same_source = self
                    .session
                    .get_source(existing.file_id)
                    .and_then(|source| {
                        source
                            .path
                            .as_ref()
                            .and_then(|path| path.canonicalize().ok())
                    })
                    == file_path.canonicalize().ok();
                anyhow::ensure!(
                    same_source,
                    "E_MODULE_PATH_COLLISION: external module '{}' conflicts with an already loaded module",
                    module_path_str
                );
                continue;
            }
            let source: Text = std::fs::read_to_string(&file_path)
                .with_context(|| {
                    format!(
                        "Cannot read external module '{}' at {}",
                        module_path_str,
                        file_path.display()
                    )
                })?
                .into();
            let file_id = self.session.load_file_snapshot(&file_path, Some(source.as_str()))?;
            let module = self
                .parse_project_module(&module_path_str, source.as_str(), file_id)
                .with_context(|| {
                    format!(
                        "Cannot parse external module '{}' at {}",
                        module_path_str,
                        file_path.display()
                    )
                })?;
            let module_path = ModulePath::from_str(module_path_str.as_str());
            let registry = self.session.module_registry();
            let module_id = registry.read().allocate_id();
            let file_id = module.file_id;
            let mut info = ModuleInfo::new(
                module_id,
                module_path.clone(),
                module.clone(),
                file_id,
                source,
            );
            info.exports = extract_exports_from_module(&module, module_id, &module_path)
                .with_context(|| format!("Cannot export external module '{}'", module_path_str))?;
            registry.write().register(info);
            self.register_inline_modules(&module, &module_path)?;
            let module = Arc::new(module);
            self.modules.insert(module_path_str.clone(), module.clone());
            self.project_modules.insert(module_path_str, module);
        }
        let registry = self.session.module_registry();
        let mut guard = registry.write();
        resolve_specific_reexport_kinds(&mut guard)?;
        resolve_glob_reexports(&mut guard)?;
        Ok(())
    }

    /// True when the input belongs to a cog that has sibling `.vr` modules, a
    /// root `mod.vr` beside `src/`, or external source cogs not checked by the
    /// single-file entry pipeline. Single-file cogs skip the redundant throwaway
    /// `check_project()` probe because `run` / `run_interpreter` immediately
    /// parses and type-checks the sole entry file (T5582 / M3A Win 4).
    #[allow(dead_code)] // Retained for direct unit tests (external_cog_sources.rs).
    pub(super) fn has_unchecked_project_modules(&self) -> Result<bool> {
        if !self.input_belongs_to_a_cog() {
            return Ok(false);
        }
        if !self.external_cog_sources()?.is_empty() {
            return Ok(true);
        }
        let entry = self
            .source_entry_path()
            .ok()
            .and_then(|p| p.canonicalize().ok());
        if let Some(ref entry_path) = entry
            && let Some(immediate_dir) = entry_path.parent()
            && let Some(manifest_root) = Self::nearest_manifest_root(immediate_dir)
            && Self::owns_source_dir(manifest_root, immediate_dir)
        {
            let source_root = manifest_root.join("src");
            let root_mod = manifest_root.join("mod.vr");
            if immediate_dir.starts_with(&source_root) && Self::regular_root_module(&root_mod)? {
                return Ok(true);
            }
        }
        let project_files = self.session.discover_project_files()?;
        let Some(ref entry_path) = entry else {
            return Ok(true);
        };
        Ok(project_files
            .iter()
            .any(|p| p.canonicalize().ok().as_ref() != Some(entry_path)))
    }

    /// Match discover_source_files even when the root module is added
    /// separately from the src tree. Never follow a symlink as a root marker.
    fn regular_root_module(path: &Path) -> Result<bool> {
        match path.symlink_metadata() {
            Ok(metadata) => Ok(metadata.is_file()),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error).with_context(|| format!("Inspect {}", path.display())),
        }
    }

    /// Determine script project membership without constructing a pipeline,
    /// loading sibling file bodies, or parsing any user source. A standalone
    /// file has no project directory walk.
    pub fn script_project_inputs(input: &Path) -> Result<ScriptProjectInputs> {
        let identity = crate::session::Session::entry_path_identity(input)?;
        Self::project_location(input, &identity)?.script_inputs(None)
    }

    /// Locate once, before reading the owning policy or walking siblings.
    pub fn project_location(entry: &Path, identity: &Path) -> Result<ProjectLocation> {
        let directory = match entry.parent() {
            Some(dir) if dir.as_os_str().is_empty() => std::env::current_dir()?,
            Some(dir) => crate::session::Session::entry_path_identity(dir)?,
            None => anyhow::bail!("source entry has no parent directory"),
        };
        let manifest = directory.ancestors().find_map(Self::project_manifest_path);
        // For a file alias, visit only the physical ancestors not already
        // covered by the invocation walk. Reuse both hits and misses at the
        // shared prefix. A nearer target package remains authoritative.
        let boundary = identity.parent().and_then(|target| {
            for dir in target.ancestors() {
                if directory.starts_with(dir)
                    && manifest.as_deref().and_then(Path::parent).is_none_or(|root| dir.starts_with(root))
                {
                    return manifest.clone();
                }
                if let Some(path) = Self::project_manifest_path(dir) {
                    return Some(path);
                }
            }
            None
        });
        Ok(ProjectLocation { directory: Some(directory), manifest, identity: identity.to_owned(), boundary })
    }

    fn project_inputs(
        location: &ProjectLocation,
        normal: bool,
        trace_load: bool,
        canonical_entry: Option<&Path>,
        package: Option<&ScriptManifest>,
    ) -> Result<ProjectInputs> {
        let manifest_found = location.policy_manifest().is_some();
        let Some(immediate_dir) = location.directory.as_deref() else {
            return Ok(ProjectInputs::default());
        };
        let input_dir = location.manifest
            .as_deref()
            .and_then(Path::parent)
            .unwrap_or(immediate_dir)
            .to_path_buf();
        let mut inputs = ProjectInputs {
            root: input_dir.clone(),
            files: List::new(),
        };

        // The stdlib `core` cog must never be eager-loaded as a user
        // project.  In `Normal` mode `core` is provided by the embedded
        // precompiled archive (+ on-demand loading), so `mount core.*`
        // already resolves without compiling core's source.  Eager-loading
        // it here pulls EVERY core module body into the compilation unit —
        // including modules unreachable from the entry point — and native
        // codegen then aborts on the first undefined stdlib leaf function
        // (`sha512_digest`, `fs_current_dir`, `equiv_inv_coherence_law`, …).
        //
        // This is precisely why `verum test --aot` failed suite-wide: the
        // harness writes its merged test file into `<cog>/target/test/`,
        // which for the `core` cog lands *inside* core, so the project walk
        // above resolves to the core root and drags in the whole stdlib.
        // The identical mounts compiled cleanly via `verum run/build --aot`
        // on a file OUTSIDE the cog.  `StdlibBootstrap` (which PRODUCES the
        // archive from core's source) does not take this path, so it is
        // unaffected.
        if normal && package.and_then(|p| p.config.as_ref().ok()).is_some_and(|cfg| cfg.cog.name == "core") {
            info!(
                "Skipping eager project-load of the stdlib `core` cog at {} — served from the precompiled archive",
                input_dir.display()
            );
            return Ok(inputs);
        }

        let mod_file = input_dir.join("mod.vr");
        let has_root_module = Self::regular_root_module(&mod_file)?;
        if trace_load {
            eprintln!(
                "[project-load] root={} mod.vr={}",
                input_dir.display(),
                has_root_module
            );
        }
        // A MANIFEST is what makes a directory a project; `mod.vr` is one
        // convention for laying one out, not the definition of one.
        //
        // Requiring `mod.vr` meant the ordinary shape — `verum.toml` with
        // `src/main.vr` beside `src/lib.vr` — loaded no sibling modules at
        // all, so `verum run` and `verum build` reported
        // `error<E402>: module `probe.lib` not found` on a project that
        // `verum check` accepted. `check` discovers project files through
        // `Session::discover_project_files`, which asks only where the
        // input is, so the two commands disagreed about which modules
        // exist. A project can be green in an editor, in CI and under
        // `check`, and still not start.
        if !manifest_found && !has_root_module {
            if trace_load {
                eprintln!(
                    "[project-load] EARLY RETURN: no verum.toml above the entry and no mod.vr at {}",
                    input_dir.display()
                );
            }
            return Ok(inputs);
        }

        // WHERE to enumerate from, which is not the same question as where
        // the project ROOT is.
        //
        // With a `mod.vr` the root is a real source root and walking it is
        // bounded by the author's own layout. Without one, the manifest can
        // sit at the top of something enormous: this repository has a
        // `verum.toml` at its root, so walking from there pulls in every
        // `.vr` file in `core/` and `vcs/` — measured, checking ONE spec
        // file went from 2.03s to 245s. Enumerate from the entry file's own
        // directory instead, which is exactly what `verum check` does
        // (`Session::discover_project_files` walks from the input, never
        // from the manifest), so the two commands see the same files. The
        // module PREFIX still comes from the manifest's cog name below —
        // that is what `mount` is written against and it is unaffected.
        // A root module describes the cog; it does not turn tests, examples
        // or tools beside src/ into application modules. Select the source
        // tree before applying the root-layout convention. Nested source
        // entry points use that same tree so sibling mounts remain available.
        let source_root = input_dir.join("src");
        let uses_source_tree = manifest_found && immediate_dir.starts_with(&source_root);
        let enumerate_from = if uses_source_tree {
            source_root
        } else if has_root_module {
            input_dir.clone()
        } else {
            immediate_dir.to_path_buf()
        };
        if trace_load {
            eprintln!(
                "[project-load] enumerating from {}",
                enumerate_from.display()
            );
        }

        // Discover all .vr files in the project directory (recursive)
        let project_files = &mut inputs.files;
        Self::discover_source_files(
            &enumerate_from, &input_dir, canonical_entry, project_files,
        )?;
        if uses_source_tree && has_root_module && canonical_entry != Some(mod_file.as_path()) {
            // Retain declarations in the cog root without walking its siblings.
            project_files.push(mod_file);
            project_files.sort();
        }

        if trace_load {
            eprintln!(
                "[project-load] discovered {} file(s): {:?}",
                project_files.len(),
                project_files
                    .iter()
                    .map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
                    .collect::<Vec<_>>()
            );
        }
        Ok(inputs)
    }

    pub(super) fn load_project_modules(&mut self) -> Result<()> {
        self.load_project_modules_for(None)
    }

    pub(super) fn load_project_modules_for(&mut self, parsed: Option<FileId>) -> Result<()> {
        let trace_load = std::env::var_os("VERUM_TRACE_PROJECT_LOAD").is_some();
        self.session.record_project_membership(None);
        let normal = matches!(self.build_mode, BuildMode::Normal);
        let (inputs, package, entry_path) = if let Some(project) = self.session.script_project() {
            let _ = self.session.entry_snapshot()?;
            let package = project.invocation.as_deref();
            let inputs = Self::project_inputs(
                &project.location, normal, trace_load, Some(&project.location.identity), package,
            )?;
            (inputs, project.invocation.clone(), project.location.identity.clone())
        } else {
            // Only a parsed input without a configured path supplies its own
            // identity. Never replace an explicit invocation or a prepared snapshot.
            let (entry, identity) = if let Some(file) = parsed
                && self.session.options().input.as_os_str().is_empty()
            {
                self.session.parsed_entry_path(file)?
            } else {
                let entry = self.source_entry_path()?;
                let identity = match parsed {
                    Some(file) if !self.session.is_inline_source(file) => {
                        Some(crate::session::Session::entry_path_identity(&entry)?)
                    }
                    _ => crate::session::Session::buffer_path_identity(&entry)?,
                };
                (entry, identity)
            };
            let location = match identity {
                Some(path) => Self::project_location(&entry, &path)?,
                None => ProjectLocation::anonymous(&entry),
            };
            let package = location.manifest.as_deref()
                .and_then(|path| ScriptManifest::capture(path, None).ok());
            let inputs = Self::project_inputs(
                &location, normal, trace_load, Some(&location.identity), package.as_deref(),
            )?;
            (inputs, package, location.identity)
        };
        let membership = inputs.membership();
        let ProjectInputs { root: input_dir, files: project_files } = inputs;
        if project_files.is_empty() {
            self.session.record_project_membership(Some(membership));
            if trace_load {
                eprintln!("[project-load] EARLY RETURN: discovery found nothing");
            }
            return Ok(());
        }

        // The project's module root is its COG NAME, not its directory
        // name.
        //
        // The directory name is an accident of the checkout; the cog name
        // is what every `module` declaration and every `mount` in the
        // project is written against. Deriving from the directory worked
        // only for `core/`, where the two happen to coincide — and quietly
        // registered every other project's modules under a root nobody
        // spells. A two-file program declaring `module demo.helper;` in a
        // directory called `projC` registered it as `projC.helper`, so
        // `mount demo.helper` reported "module not found" through `verum
        // run` while `verum check` — which derives the path differently —
        // accepted the same project. One source, two commands, two
        // verdicts.
        //
        // Manifest names carry hyphens (`verum-registry`); module paths
        // are dotted identifiers, so the conversion is the same one the
        // rest of the toolchain makes.
        let project_prefix = package.as_deref().map(|pkg| pkg.prefix.to_string())
            .unwrap_or_else(|| Self::project_prefix(&input_dir, None));

        info!(
            "Detected multi-file project '{}' in {}",
            project_prefix,
            input_dir.display()
        );

        info!("Loading {} project module(s)", project_files.len());

        // Discovery excludes the already loaded entry. Reserve its module
        // path too, so e.g. src/main/mod.vr cannot shadow src/main.vr.
        let mut module_path_to_source: std::collections::BTreeMap<String, PathBuf> =
            std::collections::BTreeMap::new();
        if entry_path.starts_with(&input_dir) {
            let owner = Self::project_module_path_for(&input_dir, &project_prefix, &entry_path);
            module_path_to_source.insert(owner, entry_path);
        }

        // A skipped or unreadable sibling must not silently disappear from
        // the cache descriptor, even on a best-effort compilation path.
        //
        // Preserve deterministic collision detection, FileId allocation order,
        // and diagnostic emission while reading + parsing multi-file projects
        // in parallel via rayon (T6977).
        let mut to_load: Vec<(Text, &PathBuf)> = Vec::with_capacity(project_files.len());
        for file_path in &project_files {
            let module_path_str = Text::from(Self::project_module_path_for(
                &input_dir,
                &project_prefix,
                file_path,
            ));
            if let Some(prev_source) = module_path_to_source.get(module_path_str.as_str()) {
                self.session.emit_diagnostic(Self::project_path_collision(
                    module_path_str.as_str(),
                    prev_source,
                    file_path,
                ));
                continue;
            }
            module_path_to_source.insert(module_path_str.as_str().to_string(), file_path.clone());

            if self.modules.contains_key(&module_path_str) {
                continue;
            }
            to_load.push((module_path_str, file_path));
        }

        let read_sources: Vec<std::io::Result<String>> = if to_load.len() >= 4 {
            use rayon::prelude::*;
            to_load
                .par_iter()
                .map(|(_, file_path)| std::fs::read_to_string(file_path))
                .collect()
        } else {
            to_load
                .iter()
                .map(|(_, file_path)| std::fs::read_to_string(file_path))
                .collect()
        };

        let mut loaded = 0;
        let mut prepared: Vec<(Text, &PathBuf, String, FileId)> = Vec::with_capacity(to_load.len());
        for ((module_path_str, file_path), source_res) in
            to_load.into_iter().zip(read_sources.into_iter())
        {
            let source_text = match source_res {
                Ok(s) => s,
                Err(e) => {
                    debug!(
                        "Failed to read project module {}: {:?}",
                        module_path_str.as_str(),
                        e
                    );
                    continue;
                }
            };
            let file_id = self.session.load_file_snapshot(file_path, Some(&source_text))?;
            loaded += 1;
            prepared.push((module_path_str, file_path, source_text, file_id));
        }

        let cfg_evaluator = self.session.cfg_evaluator().clone();
        let derive_enabled = self.session.language_features().meta.derive;
        let inject_prelude = matches!(self.build_mode, super::BuildMode::Normal);
        let parsed_results: Vec<Result<Module>> = if prepared.len() >= 4 {
            use rayon::prelude::*;
            prepared
                .par_iter()
                .map(|(module_path_str, _, source_text, file_id)| {
                    let mut module = Self::parse_module_file(
                        module_path_str,
                        source_text,
                        *file_id,
                        &cfg_evaluator,
                        derive_enabled,
                    )?;
                    if inject_prelude {
                        super::inject_implicit_prelude_mount(&mut module);
                    }
                    Ok(module)
                })
                .collect()
        } else {
            prepared
                .iter()
                .map(|(module_path_str, _, source_text, file_id)| {
                    let mut module = Self::parse_module_file(
                        module_path_str,
                        source_text,
                        *file_id,
                        &cfg_evaluator,
                        derive_enabled,
                    )?;
                    if inject_prelude {
                        super::inject_implicit_prelude_mount(&mut module);
                    }
                    Ok(module)
                })
                .collect()
        };

        for ((module_path_str, file_path, source_text, _file_id), parsed) in
            prepared.into_iter().zip(parsed_results.into_iter())
        {
            match parsed {
                Ok(module) => {
                    let module_path = ModulePath::from_str(module_path_str.as_str());
                    let module_registry = self.session.module_registry();
                    let module_id = module_registry.read().allocate_id();

                    let mut module_info = ModuleInfo::new(
                        module_id,
                        module_path.clone(),
                        module.clone(),
                        module.file_id,
                        Text::from(source_text),
                    );

                    // For project modules, export ALL items (not just public ones)
                    // since they share the same project context.
                    let export_table = Self::extract_all_exports(&module, module_id, &module_path);
                    module_info.exports = export_table;

                    // MOD-MED-1 — validate `module foo;`
                    // headers against the filesystem. Emits warnings
                    // for dangling forward-decls
                    // (E_MODULE_HEADER_FORWARD_DECL_NO_SOURCE) and
                    // inline-vs-filesystem overlaps
                    // (E_MODULE_INLINE_FILESYSTEM_OVERLAP) so users
                    // see header inconsistencies without breaking
                    // the build.
                    let header_warnings =
                        self.session.module_header_warnings(
                            file_path, &module,
                        );
                    for warning in &header_warnings {
                        let diag = verum_diagnostics::DiagnosticBuilder::warning()
                            .code(warning.code())
                            .message(warning.message())
                            .build();
                        self.session.emit_diagnostic(diag);
                    }
                    module_info.header_warnings = header_warnings.into();

                    module_registry.write().register(module_info);
                    self.register_inline_modules(&module, &module_path)?;
                    let module_rc = Arc::new(module);
                    if std::env::var_os("VERUM_TRACE_PROJECT_LOAD").is_some() {
                        eprintln!(
                            "[project-load] registered '{}' from {}",
                            module_path_str.as_str(),
                            file_path.display()
                        );
                    }
                    self.modules
                        .insert(module_path_str.clone(), module_rc.clone());
                    // Also store in project_modules so they survive self.modules.clear()
                    self.project_modules
                        .insert(module_path_str.clone(), module_rc);
                    debug!("Loaded project module: {}", module_path_str.as_str());
                }
                Err(e) => {
                    debug!(
                        "Failed to parse project module {}: {:?}",
                        module_path_str.as_str(),
                        e
                    );
                    let diag = verum_diagnostics::DiagnosticBuilder::error()
                        .message(format!("Parse error: {}", e))
                        .build();
                    self.session.emit_diagnostic(diag);
                }
            }
        }

        if loaded == project_files.len() {
            self.session.record_project_membership(Some(membership));
        }

        // Resolve re-exports within project modules
        self.resolve_loaded_reexports();

        Ok(())
    }

    /// Re-run re-export resolution across the loaded module registry so
    /// project / external-cog `public mount core.*` items resolve once
    /// scoped stdlib modules are projected into the registry (T5583 / M3B-1).
    pub(super) fn resolve_loaded_reexports(&self) {
        let module_registry = self.session.module_registry();
        let mut guard = module_registry.write();
        let _ = resolve_specific_reexport_kinds(&mut guard);
        let _ = resolve_glob_reexports(&mut guard);
    }

    /// Compute one union stdlib reachability scope across the entry module
    /// and every loaded project / external-cog sibling (T5583 / M3B-1).
    /// Returns `None` when `VERUM_FULL_STDLIB` is set or any module's closure
    /// is unavailable so the loader safely widens rather than narrows.
    pub(super) fn compute_reachable_stdlib_for_entry_and_siblings(
        &self,
        entry: &Module,
    ) -> Option<std::collections::HashSet<String>> {
        if std::env::var("VERUM_FULL_STDLIB").is_ok() {
            return None;
        }
        crate::stdlib_reachability::compute_reachable_stdlib_modules_batch(
            std::iter::once(entry).chain(self.project_modules.values().map(Arc::as_ref)),
        )
    }

    /// Recursively discover all `.vr` files under `dir`, skipping hidden
    /// directories (names starting with `.`), `target/`, and `node_modules/`.
    /// The main input file (identified by `canonical_input`) and test files
    /// (names starting with `test_`) are also excluded.
    /// The module-path prefix a project's files sit under.
    ///
    /// The COG NAME from `verum.toml`, not the checkout directory: a
    /// project cloned into `work-copy/` declares `module demo.helper;`
    /// and must register `demo.helper`, or nothing it mounts resolves.
    /// Manifest names carry hyphens (`verum-registry`); module paths are
    /// dotted identifiers, so the conversion is the same one the rest of
    /// the toolchain makes.
    pub(super) fn nearest_manifest_root(directory: &Path) -> Option<&Path> {
        directory
            .ancestors()
            .find(|root| Self::project_manifest_path(root).is_some())
    }

    /// Match the project loader's entry boundary without adopting standalone
    /// scripts elsewhere in a repository with a distant manifest.
    pub(super) fn owns_source_dir(root: &Path, directory: &Path) -> bool {
        root == directory
            || Some(root) == directory.parent()
            || directory.starts_with(root.join("src"))
    }

    /// The manifest owning an absolute source path, using the same boundary
    /// as module loading. A distant repository manifest does not adopt an
    /// unrelated standalone script outside its source tree.
    pub fn source_project_manifest(input: &Path) -> Option<PathBuf> {
        let directory = input.parent()?;
        let directory = directory.canonicalize().unwrap_or_else(|_| directory.to_path_buf());
        Self::owning_manifest(&directory)
    }

    fn owning_manifest(directory: &Path) -> Option<PathBuf> {
        let path = directory.ancestors().find_map(Self::project_manifest_path)?;
        Self::owns_source_dir(path.parent()?, directory).then_some(path)
    }

    pub(super) fn project_manifest_path(dir: &Path) -> Option<PathBuf> {
        crate::module_utils::PACKAGE_MANIFESTS
            .into_iter()
            .map(|name| dir.join(name))
            .find(|path| path.is_file())
    }

    pub(crate) fn project_prefix_for(input_dir: &std::path::Path) -> String {
        let config = Self::project_manifest_path(input_dir)
            .and_then(|manifest| crate::linker_config::ProjectConfig::load_from_file(manifest).ok());
        Self::project_prefix(input_dir, config.as_ref())
    }

    fn project_prefix(input_dir: &Path, config: Option<&crate::linker_config::ProjectConfig>) -> String {
        config
            // A linker-only manifest declares no cog prefix. The source root
            // still applies, so src/probe.vr owns "probe" in every checkout.
            .map(|cfg| cfg.cog.name.replace('-', "_"))
            .unwrap_or_else(|| {
                // Loose mod.vr trees can use a directory name as their prefix.
                // Never infer an empty module segment from a hidden directory.
                let name = input_dir
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("project");
                if verum_common::qualified_name::has_empty_module_segment(name) {
                    String::new()
                } else {
                    name.to_owned()
                }
            })
    }

    /// Eager and on-demand stdlib loading share the same source namespace.
    pub(super) fn stdlib_source_owner(root: &Path, file: &Path) -> ModulePath {
        ModulePath::for_source_file(root, "core", file)
    }

    pub(super) fn project_path_collision(
        module: &str,
        first: &Path,
        second: &Path,
    ) -> verum_diagnostics::Diagnostic {
        let owner = if module.is_empty() { "<root>" } else { module };
        // Entry-first loading and directory discovery can visit these in
        // opposite order. Keep the diagnostic independent of that choice.
        let mut paths = [first, second];
        paths.sort();
        DiagnosticBuilder::error()
            .code(verum_modules::error::ModuleErrorKind::PathCollision.code())
            .message(format!(
                "module path '{owner}' resolves to both '{}' and '{}'",
                paths[0].display(), paths[1].display()
            ))
            .help("Keep exactly one source for this module, either `<name>.vr` or `<name>/mod.vr`")
            .build()
    }

    /// The dotted module path a project file declares.
    ///
    ///   `<dir>/src/sub/foo.vr`  ->  `<cog>.sub.foo`
    ///   `<dir>/src/sub/mod.vr`  ->  `<cog>.sub`
    ///   `<dir>/mod.vr`          ->  `<cog>`
    ///
    /// ONE carrier, because the run path and the check path each had
    /// their own and the two disagreed. `check_project` derived the path
    /// from the FILE PATH alone (`lib`, or `src.lib`) while the run path
    /// derived `demo.lib` — so under `verum check` a `mount demo.lib.{…}`
    /// resolved against a registry that had never heard the name, every
    /// call into a sibling stayed untyped, and the consequences surfaced
    /// as unrelated-looking diagnostics: a complete match reported as
    /// non-exhaustive, a field reported missing on the wrong type, a
    /// result rendered through a stdlib namesake's return type.
    ///
    /// `src/` is the SOURCE ROOT, not a module segment. `core/` has no
    /// `src`, which is why the standard library never showed either
    /// half of this.
    pub(crate) fn project_module_path_for(
        input_dir: &std::path::Path,
        project_prefix: &str,
        file_path: &std::path::Path,
    ) -> String {
        let conventional_root = input_dir.join("src");
        let source_root = if file_path.starts_with(&conventional_root) {
            conventional_root.as_path()
        } else {
            input_dir
        };
        Self::source_module_path_for(source_root, project_prefix, file_path)
    }

    /// Derive a module name from an already selected source root. Every
    /// directory below it is a module segment, including one named `src`.
    fn source_module_path_for(
        source_root: &Path,
        project_prefix: &str,
        file_path: &Path,
    ) -> String {
        ModulePath::for_source_file(source_root, project_prefix, file_path).to_string()
    }

    fn discover_source_files(
        dir: &Path,
        package: &Path,
        canonical_input: Option<&Path>,
        out: &mut List<PathBuf>,
    ) -> Result<()> {
        // The selected test is already an input. Loading its neighbours would
        // merge independent entry points (and their private helpers) into it.
        // Only package-level roots are special. src/tests is a regular module.
        let test_roots = crate::module_utils::TEST_SOURCE_DIRS.map(|name| package.join(name));
        let mut pending = List::from_single(dir.to_owned());
        while let Some(directory) = pending.pop() {
            if test_roots.iter().any(|root| directory.starts_with(root)) {
                continue;
            }
            let entries = std::fs::read_dir(&directory)
                .with_context(|| format!("Cannot read source directory {}", directory.display()))?;
            for entry in entries {
                let entry = entry?;
                let path = entry.path();
                let kind = entry.file_type()?;
                if kind.is_symlink() {
                    continue;
                }
                if kind.is_dir() {
                    let name = entry.file_name();
                    let name = name.to_str().unwrap_or("");
                    if !name.starts_with('.')
                        && name != "target"
                        && name != "node_modules"
                        && !crate::module_utils::has_package_manifest(&path)?
                    {
                        pending.push(path);
                    }
                } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "vr") {
                    if let Some(input) = canonical_input
                        && path.canonicalize().ok().as_deref() == Some(input)
                    {
                        continue;
                    }
                    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                    if !stem.starts_with("test_") {
                        out.push(path);
                    }
                }
            }
        }
        out.sort();
        Ok(())
    }

    /// Extract all exports from a module regardless of visibility.
    /// Used for project-internal modules where all items should be accessible.
    /// A project file's whole surface, as the export table.
    ///
    /// A project's own files are compiled together and see each other
    /// whether or not each item said `public` — that is what a
    /// compilation unit means, and it is the ONE way this differs from
    /// a stdlib module's export table.
    ///
    /// It used to differ in a second way nobody intended. This was a
    /// COPY of `extract_exports_from_module` with the visibility check
    /// removed, and the copy had drifted: it knew Function, Type,
    /// Protocol, Const and Static, and swallowed everything else in a
    /// `_ => Ok(())`. An explicit `context` declaration was in that
    /// everything-else, so `public context Clock` was absent from the
    /// table and `mount demo.lib.{Clock}` reported "cannot find `Clock`"
    /// — which made the whole dependency-injection system unusable
    /// across module boundaries, the one place it is needed (T0892).
    ///
    /// The difference is now a POLICY on the single walk, so a future
    /// item kind cannot be added to one and missed by the other.
    fn extract_all_exports(
        module: &Module,
        module_id: ModuleId,
        module_path: &ModulePath,
    ) -> verum_modules::exports::ExportTable {
        use verum_modules::exports::{ExportVisibilityPolicy, extract_exports_with_policy};

        extract_exports_with_policy(
            module,
            module_id,
            module_path,
            ExportVisibilityPolicy::WholeSurface,
        )
        .unwrap_or_else(|e| {
            debug!("Failed to extract project-module exports: {:?}", e);
            let mut empty = verum_modules::exports::ExportTable::new();
            empty.set_module_id(module_id);
            empty.set_module_path(module_path.clone());
            empty
        })
    }

    /// Populate the module registry from the embedded CoreMetadata.
    ///
    /// Called when no filesystem stdlib directory is found (external-project
    /// invocation where the binary is installed but `core/` is not adjacent).
    ///
    /// Instead of parsing all 2500+ .vr source files (expensive, OOM-prone),
    /// we derive module paths and export tables directly from the `CoreMetadata`
    /// that was already decoded and embedded in the binary. Each unique
    /// `type.module_path` / `function.module_path` becomes a `ModuleInfo` entry
    /// whose exports are the corresponding types/functions. This is O(n) over
    /// the metadata records (~2 ms) vs O(n) over source parses (~60-120 min
    /// on the full 2540-file stdlib).
    ///
    /// `scope`, when present, restricts the whole pass — grouping included —
    /// to the user file's mount closure; see
    /// [`Self::load_stdlib_modules_scoped`].
    fn load_stdlib_from_embedded(
        &mut self,
        scope: Option<&std::collections::HashSet<String>>,
    ) -> Result<()> {
        let start = std::time::Instant::now();

        let metadata = match self.stdlib_metadata.get() {
            Some(m) => m.clone(),
            None => {
                // No metadata either — nothing we can do.
                debug!("No CoreMetadata available for embedded stdlib registry build");
                return Ok(());
            }
        };

        // STDLIB-LOAD-COST-1 probe.  Every compile pays a fixed stdlib cost
        // before it knows anything about the user's program — measured on an
        // EMPTY file: 8 MB with `--parse-only`, 721 MB once the full pipeline
        // runs, 1059 MB after typecheck.  Two candidates share that 721 MB:
        // the bincode decode of the embedded `CoreMetadata` (one 38 MB blob)
        // and the registry synthesis below (a `Vec<String>` shard per module
        // plus an `ExportTable` entry per symbol, over ~44k symbols).
        //
        // Attributing it needs a stop line between them, and no existing
        // subcommand sits there: `--parse-only` stops before both, every
        // other entry point runs both.  Setting this variable stops the
        // process the instant the decode has happened and BEFORE the
        // synthesis, so `/usr/bin/time -l` reads the decode's share alone;
        // the difference against a normal run is the synthesis's share.
        //
        // Kept in the tree because the numbers are the check that a fix
        // worked, not just the evidence that a fix was needed.
        if std::env::var_os("VERUM_PROBE_STDLIB_DECODE_ONLY").is_some() {
            eprintln!(
                "[stdlib-probe] decode-only stop: {} types, {} functions, {} protocols, loaded_shards={}",
                metadata.type_count(),
                metadata.function_count(),
                metadata.protocol_count(),
                metadata.loaded_shard_count()
            );
            std::process::exit(0);
        }

        let projection_scope = scope.map(|paths| paths.iter().map(|path| Text::from(path.as_str())).collect::<verum_common::Set<_>>());
        let module_registry = self.session.module_registry();
        let existing_ids: Map<Text, ModuleId> = module_registry.read().all_modules()
            .map(|(id, info)| (info.path.to_string().into(), *id)).collect();
        let projected = verum_types::module_projection::project_modules_from_index(
            &metadata,
            projection_scope.as_ref(),
            |path| existing_ids.get(&Text::from(path.to_string())).copied()
                .unwrap_or_else(|| module_registry.read().allocate_id()),
        )?;
        // Retain the cost probe, naming its new boundary accurately: projection
        // now includes export records, while session insertion is still pending.
        if std::env::var_os("VERUM_PROBE_STDLIB_GROUP_ONLY").is_some() {
            let symbols: usize = projected.iter().map(|module| module.exports.len()).sum();
            eprintln!("[stdlib-probe] projection-only stop: {} modules, {} symbols", projected.len(), symbols);
            std::process::exit(0);
        }
        let mut registered = 0usize;
        for module_info in projected {
            let path: Text = module_info.path.to_string().into();
            if self.modules.contains_key(&path) { continue; }
            let ast = Arc::new(module_info.ast.clone());
            module_registry.write().register(module_info);
            self.modules.insert(path, ast);
            registered += 1;
        }

        // Warm the in-memory registry cache so subsequent module-level
        // TypeChecker instances in check_project skip this work.
        //
        // NOT when scoped: this cache is process-wide and its readers take
        // it as "the stdlib registry", with no record of which closure
        // produced it.  Publishing one user file's closure would make the
        // NEXT file in the same process silently see a stdlib missing
        // whatever it alone needed — a wrong answer that reads as a
        // module-not-found in unrelated code.  A partial answer must never
        // be cached under a total answer's key.
        // A pre-populated session can also contain project declarations or
        // IDs already assigned to a different archive.
        if scope.is_none() && self.stdlib_metadata.is_embedded() && existing_ids.is_empty() {
            let cache = global_stdlib_registry_cache();
            let mut guard = cache.write().unwrap_or_else(|p| p.into_inner());
            if guard.is_none() {
                let reg = module_registry.read();
                *guard = Some(reg.deep_clone());
            }
        }

        let elapsed = start.elapsed();
        info!(
            "Built stdlib module registry from CoreMetadata: {} modules in {:.2}ms",
            registered,
            elapsed.as_secs_f64() * 1000.0
        );
        if std::env::var_os("VERUM_TRACE_PHASES").is_some() {
            match scope {
                Some(s) => eprintln!(
                    "[stdlib-registry] scoped closure={} modules, built={} in {:.2}ms",
                    s.len(),
                    registered,
                    elapsed.as_secs_f64() * 1000.0
                ),
                None => eprintln!(
                    "[stdlib-registry] UNSCOPED built={} in {:.2}ms",
                    registered,
                    elapsed.as_secs_f64() * 1000.0
                ),
            }
        }
        Ok(())
    }

    /// Discover all .vr files in the stdlib directory.
    fn discover_stdlib_files(&self, stdlib_path: &Path) -> Result<List<PathBuf>> {
        let mut files = List::new();
        self.discover_stdlib_files_recursive(stdlib_path, &mut files, 0)?;
        Ok(files)
    }

    /// Recursively discover .vr files in stdlib directory.
    fn discover_stdlib_files_recursive(
        &self,
        dir: &Path,
        files: &mut List<PathBuf>,
        depth: usize,
    ) -> Result<()> {
        const MAX_DEPTH: usize = 10;

        if depth >= MAX_DEPTH || !dir.is_dir() {
            return Ok(());
        }

        // REPRODUCIBILITY (T0736): see the note on the sibling walk above —
        // directory order is not project order.
        let mut entries: Vec<std::fs::DirEntry> = std::fs::read_dir(dir)?.flatten().collect();
        entries.sort_by_key(|e| e.path());
        for entry in entries {
            let path = entry.path();

            if path.is_symlink() {
                continue;
            }

            if path.is_dir() {
                // Skip directories that contain non-stdlib source:
                //  * `examples/` — demo code with unsupported features.
                //  * `target/`   — build artefacts.  Cargo emits compiled
                //    bytecode here AND the test runner stages merged
                //    test sources (`target/test/test_*.merged.vr`) which,
                //    if walked, get precompiled as `core.target.test.<fn>`
                //    and shadow user-side `@test` functions of the same
                //    bare name at archive-load time — root cause of the
                //    "test fails with stale assertion at pc=N" class.
                //  * `node_modules/` — JS dependency tree from any
                //    embedded tooling; not Verum source.
                //  * `.git/` / dotted — VCS and hidden tooling caches.
                let dir_name = path.file_name().and_then(|n| n.to_str());
                if matches!(
                    dir_name,
                    Some("examples")
                        | Some("target")
                        | Some("node_modules")
                ) {
                    continue;
                }
                if dir_name.is_some_and(|n| n.starts_with('.')) {
                    continue;
                }
                self.discover_stdlib_files_recursive(&path, files, depth + 1)?;
            } else if path.extension().is_some_and(|ext| ext == "vr") {
                // Defence-in-depth: even when the target/ exclusion
                // above eventually misses (e.g. a future refactor
                // changes the dir layout), test merged files have
                // a recognisable name shape (`test_*.merged.vr`) and
                // are skipped by stem — they are output of the test
                // runner's `synthesise_test_input_with_crate_root`
                // helper, never authored source.
                let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
                if stem.starts_with("test_") && stem.ends_with(".merged") {
                    continue;
                }
                files.push(path);
            }
        }

        Ok(())
    }

    /// Project declarations keep their lexical prelude when a sibling or
    /// an external cog consumes their signatures in a different checker.
    fn parse_project_module(
        &mut self,
        module_path: &Text,
        source: &str,
        file_id: FileId,
    ) -> Result<Module> {
        let mut module = Self::parse_module_file(
            module_path, source, file_id, self.session.cfg_evaluator(),
            self.session.language_features().meta.derive,
        )?;
        if matches!(self.build_mode, super::BuildMode::Normal) {
            super::inject_implicit_prelude_mount(&mut module);
        }
        Ok(module)
    }

    /// Parse a module and attach its spans to the source file in this session.
    fn parse_module_file(
        module_path: &Text,
        source: &str,
        file_id: FileId,
        evaluator: &verum_ast::cfg::CfgEvaluator,
        derive_enabled: bool,
    ) -> Result<Module> {
        let mut module = VerumParser::new().parse_module_str(source, file_id).map_err(|errors| {
            let details: List<Text> = errors.iter().map(|error| error.to_string().into()).collect();
            anyhow::anyhow!("parsing {module_path}: {}", details.join("\n"))
        })?;
        crate::owned_source_semantics::prepare_source_module(&mut module, evaluator, derive_enabled)?;
        Ok(module)
    }

    /// Register inline modules (modules defined with `public module name { ... }`)
    ///
    /// This is needed for modules like `std.prelude` which are defined inline
    /// in `core/mod.vr` rather than in their own file.
    pub(super) fn register_inline_modules(
        &self, parent_module: &Module, parent_path: &ModulePath,
    ) -> Result<()> {
        crate::owned_source_semantics::register_inline_sources(
            &self.session.module_registry(), &parent_path.to_string(), parent_module,
        )
    }

    /// Parse source and register meta declarations (Pass 1)
    pub(super) fn parse_and_register(&mut self, path: &Text, source: &Text) -> Result<Module> {
        // Load source as a string (files are already loaded in sources map)
        let virtual_path = PathBuf::from(path.as_str());
        let file_id = self
            .session
            .load_source_string(source.as_str(), virtual_path.clone())?;

        // Decide library-mode vs script-mode parsing based on shebang
        // autodetection or the entry-source script_mode flag. See
        // `should_parse_as_script` for the full rule.
        let script = should_parse_as_script(
            source.as_str(),
            self.session.options(),
            Some(virtual_path.as_path()),
        );

        // Parse
        let parser = VerumParser::new();
        let parse_result = if script {
            parser.parse_module_script_str(source.as_str(), file_id)
        } else {
            let lexer = Lexer::new(source.as_str(), file_id);
            parser.parse_module(lexer, file_id)
        };
        let mut module = parse_result.map_err(|errors| {
            let error_count = errors.len();
            for error in errors {
                let diag = DiagnosticBuilder::error()
                    .message(format!("Parse error: {}", error))
                    .build();
                self.session.emit_diagnostic(diag);
            }
            anyhow::anyhow!("Parsing failed with {} error(s)", error_count)
        })?;

        // Apply @cfg conditional compilation filtering
        // Filter out items that don't match the current target configuration.
        // This ensures platform-specific code (e.g., FFI blocks with @cfg(unix))
        // is excluded when compiling for incompatible targets.
        let cfg_evaluator = self.session.cfg_evaluator();
        let filtered_count = crate::owned_source_semantics::prepare_source_module(
            &mut module, cfg_evaluator, self.session.language_features().meta.derive,
        )?;
        if filtered_count > 0 {
            debug!(
                "  Filtered {} item(s) based on @cfg predicates in {}",
                filtered_count,
                path.as_str()
            );
        }

        // Implicit prelude — user compiles only; stdlib bootstrap
        // defines the prelude and must not self-inject.
        if matches!(self.build_mode, BuildMode::Normal) {
            crate::pipeline::inject_implicit_prelude_mount(&mut module);
        }

        // Register meta functions and macros
        for item in &module.items {
            match &item.kind {
                ItemKind::Function(func) if func.is_meta => {
                    // Register meta function
                    if let Err(e) = self
                        .meta_registry
                        .register_meta_function(&Text::from(path.as_str()), func)
                    {
                        let diag = DiagnosticBuilder::error()
                            .message(format!("Failed to register meta function: {}", e))
                            .build();
                        self.session.emit_diagnostic(diag);
                    }
                }

                ItemKind::Meta(_meta_decl) => {
                    // Register macro
                    // Note: This would need actual macro extraction logic
                    debug!("  Found macro declaration (registration pending)");
                }

                _ => {
                    // Other items don't need registration
                }
            }
        }

        // Header validation at the parse_and_register
        // user-source path. Surfaces dangling forward-decls and
        // inline-vs-filesystem overlaps for files that don't go
        // through phase_parse (e.g. multi-source registration in
        // run_full_compilation).
        let header_warnings = verum_modules::loader::validate_module_headers_against_filesystem(
            &PathBuf::from(path.as_str()),
            &module,
        );
        for warning in header_warnings {
            let diag = DiagnosticBuilder::warning()
                .code(warning.code())
                .message(warning.message())
                .build();
            self.session.emit_diagnostic(diag);
        }

        Ok(module)
    }
}
