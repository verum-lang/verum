//! Reuse the result of a successful, diagnostic-free project admission.
//! Scope the cache to the invocation. Resolve installed packages before this
//! point, and do not cache projects with inputs outside the local source set.
use crate::commands::file::{script_cache_deps, validated_cached_image};
use crate::config::{Dependency, Manifest};
use crate::error::{CliError, Result};
use crate::script::cache::{self, CacheKey, ScriptCache};
use crate::ui;
use std::path::Path;
use std::sync::Arc;
use verum_common::Text;
use verum_compiler::pipeline::CompilationPipeline;
use verum_compiler::session::{ScriptProjectInputs, Session};

const VERSION: &str = env!("CARGO_PKG_VERSION");

pub(super) struct ProjectCache {
    store: ScriptCache,
    key: CacheKey,
    source: Text,
    path: Text,
    project: ScriptProjectInputs,
}

impl ProjectCache {
    /// Discovery is optional. An unsupported environment, custom library,
    /// overlapping package roots or a path alias takes the ordinary pipeline.
    pub(super) fn prepare(
        session: &Session,
        manifest_path: &Path,
        manifest_source: &str,
        manifest: &Manifest,
    ) -> Option<Self> {
        if !manifest.dev_dependencies.is_empty()
            || !manifest.build_dependencies.is_empty()
            || manifest.dependencies.iter().any(|(name, dep)| {
                name.as_str() != "stdlib" || !matches!(dep, Dependency::Simple(_))
            })
        {
            return None;
        }
        if std::env::vars_os().any(|(name, value)| {
            let name = name.to_string_lossy().to_ascii_uppercase();
            match name.as_str() {
                "VERUM_HOME"
                | "VERUM_BASELINE_JIT"
                | "VERUM_SAFEPOINT_GC_THRESHOLD"
                | "VERUM_SAFEPOINT_GC_TRACE" => false,
                "VERUM_VERBOSE" => value != "0" && value != "1",
                _ => name.starts_with("VERUM_"),
            }
        }) {
            return None;
        }
        let bake = verum_compiler::embedded_stdlib_vbc::runtime_bake_identity()?;
        let input = &session.options().input;
        if !input.symlink_metadata().ok()?.is_file()
            || !manifest_path.symlink_metadata().ok()?.is_file()
        {
            return None;
        }
        let identity = Session::entry_path_identity(input).ok()?;
        let manifest_id = manifest_path.canonicalize().ok()?;
        let location = CompilationPipeline::project_location(input, &identity).ok()?;
        if location.policy_manifest()?.canonicalize().ok()? != manifest_id
            || location.declaration_manifest()?.canonicalize().ok()? != manifest_id
        {
            return None;
        }
        let project = location.script_inputs(Some(manifest_source)).ok()?;
        let path = identity.to_str()?;
        let source = std::fs::read_to_string(&identity).ok()?;
        let options = session.options();
        let key = cache::key_for(
            source.as_bytes(),
            VERSION,
            &[
                "project-run-v2",
                path,
                input.to_str()?,
                manifest_id.to_str()?,
                blake3::hash(manifest_source.as_bytes()).to_hex().as_str(),
                project.membership.to_hex().as_str(),
                bake,
                options
                    .language_features
                    .cache_digest()
                    .ok()?
                    .to_hex()
                    .as_str(),
                options.verify_mode.as_str(),
                &format!("{:?}", options.verify_strategy),
                &options.optimization_level.to_string(),
                &format!("{:?}", options.debug_assertions_override),
            ],
        )
        .ok()?;
        Some(Self {
            store: ScriptCache::at_default().ok()?,
            key,
            source: source.into(),
            path: path.into(),
            project,
        })
    }

    /// The loaded snapshot owns the entry file ID even on a hit. A cached
    /// sibling may never select the entry point for us.
    pub(super) fn load(
        &self,
        session: &mut Session,
    ) -> Result<Option<(verum_ast::FileId, verum_vbc::interpreter::InterpreterImage)>> {
        let file = session
            .load_entry_snapshot(
                self.source.as_str(),
                Path::new(self.path.as_str()),
                &self.project,
            )
            .map_err(|e| CliError::Custom(format!("Load project snapshot: {e}")))?;
        let cached = self.store.lookup_if(self.key, |meta| {
            meta.source_path == self.path.as_str()
                && meta.source_len == self.source.len() as u64
                && meta.compiler_version == VERSION
                && (!self.project.has_siblings
                    || meta
                        .deps
                        .iter()
                        .any(|d| matches!(d, cache::CacheDep::Source { .. })))
                && meta.deps.iter().all(cache::CacheDep::matches_disk)
        });
        Ok(validated_cached_image(cached).map(|module| (file, module)))
    }

    pub(super) fn publish(&self, session: &Session) {
        // The hit path cannot replay arbitrary diagnostics. Only publish
        // when discovery agreed with the bytes bound to this session.
        let Some(deps) = script_cache_deps(session, self.project.membership) else {
            return;
        };
        if self.project.has_siblings
            && !deps
                .iter()
                .any(|d| matches!(d, cache::CacheDep::Source { .. }))
        {
            return;
        }
        let Some(mut vbc) = session.take_compiled_vbc() else {
            return;
        };
        match verum_vbc::serialize::serialize_pruned_interpreter_cache(Arc::make_mut(&mut vbc)) {
            Ok(bytes) => {
                if let Err(e) = self.store.store(
                    self.key,
                    &bytes,
                    self.path.as_str(),
                    self.source.len() as u64,
                    VERSION,
                    deps.into(),
                ) {
                    ui::warn(&format!("Project cache store failed: {e}"));
                }
            }
            Err(e) => ui::warn(&format!("Project cache serialization failed: {e}")),
        }
    }
}
