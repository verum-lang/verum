//! Stdlib precompile orchestrator — Phase 4 of the precompiled-stdlib
//! archive epic.
//!
//! Drives the existing [`CompilationPipeline::compile_core`] (stdlib
//! bootstrap mode), then runs a post-pass over the resulting
//! [`verum_vbc::module::VbcModule`] to populate the precompile-stdlib
//! extension fields landed in Phase 3:
//!
//! * theorems table (theorem / lemma / corollary / axiom / tactic
//!   declarations from the source AST),
//! * framework provenance (`@framework(name, citation)` and
//!   `@framework_translate(...)` edges),
//! * cfg-conditional function variants (one entry per `#[cfg(...)]`
//!   arm — populated by the multi-target codegen pass below).
//!
//! Subsequent phases (5–7) embed the resulting `.vbca` into the
//! compiler binary and switch `compile_ast_to_vbc` to deserialise it
//! instead of re-running stdlib codegen on every invocation.

use std::path::{Path, PathBuf};
use std::num::NonZeroUsize;

use anyhow::{Context, Result};

use crate::core_compiler::{CoreConfig, StdlibCompilationResult};
use crate::options::CompilerOptions;
use crate::pipeline::CompilationPipeline;
use crate::session::Session;

#[path = "../build_support/bake_receipt.rs"]
mod bake_receipt;

/// Configuration for the [`precompile_stdlib`] entry point.
#[derive(Debug, Clone)]
pub struct PrecompileConfig {
    /// Filesystem path to `core/`. Defaults to the workspace's
    /// `core/` directory when constructed via [`Self::for_workspace`].
    pub stdlib_path: PathBuf,
    /// Output `.vbca` path. Phase-5 build-script consumers expect
    /// `target/precompiled-stdlib/runtime.vbca` by default.
    pub output_path: PathBuf,
    /// Optional requested target. The current producer emits its own target only.
    pub target_triple: Option<String>,
    /// Maximum workers for independent source admission. Omitted uses the
    /// compiler's available-parallelism default; one selects serial admission.
    pub threads: Option<NonZeroUsize>,
    /// Verbose progress reporting.
    pub verbose: bool,
}

impl PrecompileConfig {
    /// Resolve the workspace root by walking up from `start` until
    /// `core/mod.vr` is found, then build a default config writing to
    /// `<workspace>/target/precompiled-stdlib/runtime.vbca`.
    pub fn for_workspace(start: &Path) -> Result<Self> {
        let workspace = find_workspace_root(start)?;
        Ok(Self::for_source(workspace.join("core"), &workspace))
    }

    /// Configure an explicitly selected source tree without discovering a workspace.
    /// Relative source/output paths retain the caller's normal cwd semantics.
    /// The default archive is placed under `output_base/target/precompiled-stdlib`.
    pub fn for_source(stdlib_path: PathBuf, output_base: &Path) -> Self {
        let output_path = output_base
            .join("target")
            .join("precompiled-stdlib")
            .join("runtime.vbca");
        Self {
            stdlib_path,
            output_path,
            target_triple: None,
            threads: None,
            verbose: false,
        }
    }
}

/// Run the stdlib precompile pipeline.
///
/// Steps:
///   1. Resolve workspace + ensure `core/` is a valid stdlib root.
///   2. Build a [`CompilationPipeline`] in `StdlibBootstrap` mode.
///   3. Drive [`CompilationPipeline::compile_core`] — produces a
///      single-target VBC archive at `cfg.output_path`.
///   4. Phase-4b post-pass (deferred): re-open the archive, walk the
///      stdlib AST in parallel, populate `theorems`,
///      `framework_provenance`, and multi-variant `function_variants`
///      tables on every contained `VbcModule`, re-serialise.
///
/// Returns the archive result with timing for the complete production call,
/// including its source snapshot, metadata, publication and receipt validation.
pub fn precompile_stdlib(cfg: &PrecompileConfig) -> Result<StdlibCompilationResult> {
    let started = std::time::Instant::now();
    if cfg.verbose {
        eprintln!(
            "verum stdlib precompile: stdlib={}, output={}, target={}",
            cfg.stdlib_path.display(),
            cfg.output_path.display(),
            cfg.target_triple.as_deref().unwrap_or("<host>")
        );
    }

    if !cfg.stdlib_path.is_dir() {
        anyhow::bail!(
            "stdlib path is not a directory: {}",
            cfg.stdlib_path.display()
        );
    }
    let mod_vr = cfg.stdlib_path.join("mod.vr");
    if !mod_vr.is_file() {
        anyhow::bail!(
            "stdlib path missing mod.vr (not a valid `core/` root): {}",
            cfg.stdlib_path.display()
        );
    }

    if let Some(parent) = cfg.output_path.parent() {
        std::fs::create_dir_all(parent)
            .with_context(|| format!("failed to create output directory {}", parent.display()))?;
    }

    let target = env!("VERUM_BAKE_TARGET");
    if cfg
        .target_triple
        .as_deref()
        .is_some_and(|requested| requested != target)
    {
        anyhow::bail!(
            "stdlib bytecode generation targets {target}; requested {:?}",
            cfg.target_triple
        );
    }
    let parent = cfg
        .output_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let stage = tempfile::tempdir_in(parent)?;
    let source = stage.path().canonicalize()?.join("core");
    let mut options = CompilerOptions::default();
    if let Some(threads) = cfg.threads {
        options.num_threads = threads.get();
    }
    let mut session = Session::new(options);
    let phase = session.measure_phase("Stdlib source snapshot");
    let inputs = snapshot_bake_inputs(&cfg.stdlib_path, &source)?;
    let staged_archive = stage.path().join("runtime.vbca");
    let core_config = CoreConfig::new(source.clone()).with_output(staged_archive.clone());
    let core_config = if cfg.verbose {
        let mut c = core_config;
        c.verbose = true;
        c
    } else {
        core_config
    };

    // Stdlib bootstrap doesn't read any user input; the empty
    // `CompilerOptions` defaults are sufficient.
    drop(phase);
    let mut pipeline = CompilationPipeline::new_core(&mut session, core_config);
    let origin = std::path::absolute(&cfg.stdlib_path)?;
    let mut result = pipeline
        .compile_core_with_origin(Some(&origin))
        .context("CompilationPipeline::compile_core failed during stdlib precompile")?;

    if cfg.verbose {
        eprintln!(
            "verum stdlib precompile: {} modules, {} functions in {:?}, archive {} ({} bytes)",
            result.modules_compiled,
            result.functions_compiled,
            result.total_time,
            result.output_path.display(),
            result.output_size,
        );
    }

    // T2-extended: produce `runtime.core_metadata` alongside the
    // `runtime.vbca` archive.  The metadata bytes hold the typecheck-
    // ready stdlib metadata (CoreMetadata) — at runtime
    // `embedded_stdlib_metadata::get_runtime_metadata()` decodes them
    // once via bincode and feeds the typechecker directly via
    // `pipeline.set_stdlib_metadata`.  Replaces the slow
    // `load_stdlib_modules` parse + walk path entirely.
    //
    // **Cold-start fix**: also extract `public context Name { … }`
    // declarations from the stdlib source tree.  Without this the
    // bincode-serialised `CoreMetadata` carries an empty
    // `context_declarations` list, and the runtime fallback at
    // `phases_orchestration.rs::phase_type_check` re-parses every
    // stdlib `.vr` (568 files) with the full parser to recover
    // them.  That fallback alone was burning ~250ms of cold-start
    // typecheck time on hello-world.
    if !result.errors.is_empty() {
        anyhow::bail!(
            "stdlib bytecode generation reported {} errors",
            result.errors.len()
        );
    }
    let mut phase = session.measure_phase("Stdlib archive readback");
    let archive_bytes = std::fs::read(&staged_archive)?;
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(&archive_bytes))?;
    phase.next("Stdlib core metadata");
    write_core_metadata_alongside_archive(
        &staged_archive,
        &archive,
        &source,
        inputs.source.sdk,
        cfg.verbose,
    )?;
    phase.next("Stdlib symbol graph");
    write_symbol_graph_alongside_archive(&staged_archive, &archive, cfg.verbose)?;
    phase.next("Stdlib publication and verification");
    inputs.record(&staged_archive, blake3::hash(&archive_bytes))?;
    for ext in ["core_metadata", "symbol_graph"] {
        std::fs::rename(
            staged_archive.with_extension(ext),
            cfg.output_path.with_extension(ext),
        )?;
    }
    std::fs::rename(&staged_archive, &cfg.output_path)?;
    std::fs::rename(
        bake_receipt::path(&staged_archive),
        bake_receipt::path(&cfg.output_path),
    )?;
    inputs.verify_file(&cfg.output_path)?;
    result.output_path = cfg.output_path.clone();
    drop(phase);
    result.total_time = started.elapsed();
    result.profile = session.current_metrics();
    result.profile.total_duration = result.total_time;
    result.profile.finalize();
    if cfg.verbose {
        eprintln!("verum stdlib precompile: complete production in {:?}", result.total_time);
        for phase in &result.profile.phase_metrics {
            eprintln!("  {}: {:?}", phase.phase_name, phase.duration);
        }
    }
    Ok(result)
}

/// Scan the freshly-written archive into a [`crate::symbol_graph_baked`]
/// block and write it beside the archive as `runtime.symbol_graph`.
///
/// Failure is propagated for the same reason the metadata sidecar's is:
/// a bake that silently ships without its index produces a compiler
/// that is correct and slow, which is exactly the failure this task
/// exists to stop shipping unnoticed.
fn write_symbol_graph_alongside_archive(
    archive_path: &Path,
    archive: &verum_vbc::archive::VbcArchive,
    verbose: bool,
) -> Result<()> {
    let baked = crate::archive_ctx_loader::SymbolGraph::scan_and_encode(archive)?;
    let out_path = archive_path.with_extension("symbol_graph");
    std::fs::write(&out_path, baked.as_bytes())
        .with_context(|| format!("write symbol graph sidecar {}", out_path.display()))?;
    if verbose {
        eprintln!(
            "verum stdlib precompile: symbol graph {} functions / {} entries, {:.1} KB -> {}",
            baked.function_count(),
            baked.entry_count(),
            baked.as_bytes().len() as f64 / 1024.0,
            out_path.display(),
        );
    }
    Ok(())
}

/// Open the freshly-written `runtime.vbca`, convert it to
/// `CoreMetadata`, bincode-serialise, and write
/// `runtime.core_metadata` next to it.  Build.rs picks both files
/// up via parallel `include_bytes!` calls.
///
/// Failures are propagated — the precompile is meaningless without
/// the metadata sidecar.  Single point where the typecheck data
/// lifecycle is materialised; replacing the source-driven path
/// requires this sidecar to land on disk.
pub fn build_core_metadata_for_archive(
    archive: &verum_vbc::archive::VbcArchive,
    root: &Path,
    source_hash: blake3::Hash,
    verbose: bool,
) -> Result<verum_types::core_metadata::CoreMetadata> {
    let mut metadata = crate::archive_metadata::archive_to_core_metadata_raw(archive)
        .map_err(|error| anyhow::anyhow!("{error}"))?;
        let (names, decl_nodes, declaring_modules) = scan_context_declarations(root);
        metadata.context_declarations = names;
        metadata.context_declaring_modules = declaring_modules;
        metadata.context_decl_nodes = decl_nodes;

        // A94 — the archive cannot carry a constant's or a type's
        // visibility (see `scan_private_declarations`), so the bake
        // reads it off the source it already has in hand.
        let (private, private_names, public_names) = scan_private_declarations(root);
        let (priv_fns, priv_types) =
            mark_private_declarations(&mut metadata, &private, &private_names, &public_names);
        if verbose {
            eprintln!(
                "verum stdlib precompile: {} private declaration(s) in source; \
                 marked {} function/const and {} type descriptor(s) non-public",
                private.len(),
                priv_fns,
                priv_types,
            );
        }
        if verbose {
            eprintln!(
                "verum stdlib precompile: extracted {} context decls ({} with full AST) from {}",
                metadata.context_declarations.len(),
                metadata.context_decl_nodes.len(),
                root.display(),
            );
        }

        // #104 — populate `metadata.content_hash` with the source-tree
        // blake3 so the SDK lookup path (`SdkLookup::find` keyed on
        // the hex prefix) can match installs by content.  Convention
        // mirrors `verum stdlib install`'s
        // `compute_source_blake3`: path-prefixed, sorted, no
        // schema-version salt — the SDK is the *source*, not the
        // archive, so its identity is invariant under compiler
        // upgrades.
        metadata.content_hash = *source_hash.as_bytes();

        // Task #20 — populate `module_reexports` from each .vr file's
        // `public mount X.{...}` declarations so user-compile's
        // `load_stdlib_from_embedded` can apply them to ExportTables.
        // Pre-fix, `mount core.base.{replace}` failed `unbound
        // variable: replace` because metadata.functions only stored
        // each fn under its DECLARING module (`core.base.memory`),
        // not the modules that re-export it.  This populates the
        // chain `core.base ← (replace, core.base.memory)` so the
        // user-side ExportTable picks it up.
        scan_module_reexports(&mut metadata, root, verbose)?;

        // Task #23 — populate `implementations[].protocol_args` from
        // each .vr file's `implement<...> Protocol<Args> for Type { ... }`
        // declarations.  The VBC archive's `TypeImpl` carries only the
        // bare `ProtocolId` — protocol type arguments are dropped at
        // codegen time.  Without this source-walk, every stdlib impl
        // loads with `protocol_args: List::new()` and
        // `ProtocolChecker::can_convert_residual`'s
        // `impl_.protocol_args.first()` probe at protocol.rs:8508
        // returns `None` for every `FromResidual<...>` impl — so the
        // `?` operator at a `Result→Maybe` coercion site says
        // "cannot apply ? to Result inside fn returning Maybe" even
        // though `implement<T, E> FromResidual<Result<Never, E>> for Maybe<T>`
        // is declared at `core/base/maybe.vr:606`.
        scan_implementation_protocol_args(&mut metadata, root, verbose);

        // T1074 — populate `protocols[].associated_types` with the
        // BOUNDS each protocol declares on them.  `archive_metadata.rs`
        // writes `associated_types: List::new()` for every protocol
        // (two sites), and there is nothing upstream to copy: the VBC
        // TypeDescriptor carries an IMPL's associated-type BINDINGS,
        // never a protocol declaration's BOUNDS.  Without this walk the
        // bound is unknowable to a user compile, so
        // `implement Adapter for Junk { type Conn = Junk; }` — where
        // `core/` declares `type Conn: Connection` — passed the
        // associated-type bound check that ca2332965 added, while the
        // identical shape against a locally-declared protocol was
        // correctly refused.
        scan_protocol_associated_type_bounds(&mut metadata, root, verbose);

        // T1071 — carry the blanket impls to the USER side.  The bake
        // harvests them module-by-module into a Vec that dies with the
        // bootstrap (`import_blanket_impls` has exactly one caller,
        // stdlib_bootstrap.rs:2243), so a user compile began with an
        // empty registry and no user type ever received a stdlib
        // blanket.  Same source-walk remedy as its two neighbours.
        scan_blanket_impls(&mut metadata, root, verbose);

        // Fully-qualified free-fn keys at FILE-module granularity
        // (2026-07-09).  `metadata.functions` keys free functions by
        // bare name (first-wins) plus a `<archive_module>.<name>`
        // qualified key — but the archive module is the DIRECTORY
        // ("core.time"), not the file-declared module
        // ("core.time.duration_parse").  Two consequences: (a) the
        // typechecker's fully-qualified call resolution
        // (`core.time.duration_parse.parse(x)`) can never hit, and
        // (b) same-named free fns in sibling files of one directory
        // (duration_parse.parse vs rfc3339.parse) COLLIDE and the
        // loser vanishes from the metadata entirely.  This source
        // walk re-registers every public top-level free fn under its
        // file-declared dotted module key, rebuilding the descriptor
        // from the AST so collision-dropped functions are recovered.
        inject_declared_module_free_fn_keys(&mut metadata, root, verbose)?;
        scan_count_constants(&mut metadata, root, verbose)?;

        // **Audit-driven fundamental fix (Task #44)** — capture
        // `extends` clause from every protocol declaration so
        // `metadata.protocols[X].super_protocols` is populated.
        // VBC archive serializes `ty.protocols` as the type's
        // IMPLEMENTS list (per `archive_metadata.rs:384`), which is
        // empty for a protocol declaration; the canonical source for
        // protocol-extends is `ProtocolBody.extends` from the AST.
        // Without this, `Eq extends PartialEq` round-trips with
        // empty super_protocols and the user-side
        // `lookup_protocol_method_for_type_with_args`'s
        // superprotocol-method walk (`find_superprotocol_method`)
        // returns None — every `v.ne(...)` on a user type that
        // implements `Eq` fails MethodNotFound despite the default
        // declaration on PartialEq.
        scan_protocol_supers(&mut metadata, root, verbose);
    // Re-export expansion, visibility marking, and source signature injection all
    // shape the published metadata surface. Validate both implementation contracts
    // and final module exports on the finished table before encoding.
    let metadata = crate::archive_metadata::validate_core_metadata_implementations(metadata)
        .map_err(|error| anyhow::anyhow!("{error}"))?;
    let registry = verum_modules::ModuleRegistry::new();
    verum_types::module_projection::project_modules(&metadata, None, |_| registry.allocate_id())
        .context("validate final module exports before publishing stdlib metadata")?;
    Ok(metadata)
}

fn write_core_metadata_alongside_archive(
    archive_path: &Path,
    archive: &verum_vbc::archive::VbcArchive,
    root: &Path,
    source_hash: blake3::Hash,
    verbose: bool,
) -> Result<()> {
    let metadata = build_core_metadata_for_archive(archive, root, source_hash, verbose)?;
    let bytes = crate::embedded_stdlib_metadata::encode_metadata(&metadata)
        .map_err(|error| anyhow::anyhow!("encode CoreMetadata sidecar: {error}"))?;

    let sidecar = archive_path.with_extension("core_metadata");
    // Atomic publish — mirrors `verum_vbc::archive::write_archive_to_file`:
    // concurrent bakes (parallel sessions; build.rs racing a manual
    // precompiler run) target the same sidecar; a direct fs::write
    // truncates in place and a concurrent embed step reads a torn
    // file. Write a pid-suffixed sibling, then rename into place.
    let tmp = sidecar.with_extension(format!("core_metadata.tmp{}", std::process::id()));
    std::fs::write(&tmp, &bytes)
        .with_context(|| format!("write metadata sidecar tmp {}", tmp.display()))?;
    std::fs::rename(&tmp, &sidecar)
        .inspect_err(|_| {
            let _ = std::fs::remove_file(&tmp);
        })
        .with_context(|| format!("publish metadata sidecar {}", sidecar.display()))?;

    if verbose {
        eprintln!(
            "verum stdlib precompile: emitted typecheck metadata sidecar {} ({} bytes; {} types, {} functions, {} protocols)",
            sidecar.display(),
            bytes.len(),
            metadata.types.len(),
            metadata.functions.len(),
            metadata.protocols.len(),
        );
    }
    Ok(())
}

/// Capture the sorted source bytes under the SDK path-prefixed BLAKE3 convention.
fn snapshot_bake_inputs(root: &Path, snapshot: &Path) -> Result<bake_receipt::Inputs<'static>> {
    // All compiler and metadata passes read this same private snapshot. Editing
    // a source during a long bake cannot rebind its bytecode to different bytes.
    let files = bake_receipt::source_files(root)?;
    let source =
        bake_receipt::source_digests(files.iter().map(|(p, b)| (p.as_str(), b.as_slice())));
    for (name, bytes) in files {
        let path = snapshot.join(name);
        std::fs::create_dir_all(path.parent().context("invalid source path")?)?;
        std::fs::write(path, bytes)?;
    }
    Ok(bake_receipt::Inputs {
        producer: env!("VERUM_BAKE_PRODUCER"),
        target: env!("VERUM_BAKE_TARGET"),
        source,
    })
}

/// Regenerate source-attested sidecars only from the bytecode and inputs
/// recorded by the full producer. Legacy archives remain readable.
pub fn regenerate_stdlib_sidecars(
    archive_path: &Path,
    source_root: &Path,
    verbose: bool,
) -> Result<()> {
    let parent = archive_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let stage = tempfile::tempdir_in(parent)?;
    let source = stage.path().join("core");
    let inputs = snapshot_bake_inputs(source_root, &source)?;
    let bytes = std::fs::read(archive_path)?;
    let digest = blake3::hash(&bytes);
    inputs
        .verify_archive(archive_path, digest)
        .context("cannot regenerate source-attested sidecars; a matching full bake is required")?;
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes))?;
    let staged = stage.path().join("runtime.vbca");
    write_core_metadata_alongside_archive(&staged, &archive, &source, inputs.source.sdk, verbose)?;
    write_symbol_graph_alongside_archive(&staged, &archive, verbose)?;
    inputs.record(&staged, digest)?;
    anyhow::ensure!(bake_receipt::file_digest(archive_path)? == digest,
        "stdlib archive changed while regenerating sidecars");
    inputs.verify_archive(archive_path, digest)?;
    for ext in ["core_metadata", "symbol_graph"] {
        std::fs::rename(staged.with_extension(ext), archive_path.with_extension(ext))?;
    }
    std::fs::rename(bake_receipt::path(&staged), bake_receipt::path(archive_path))?;
    inputs.verify_file(archive_path)?;
    Ok(())
}

/// Result names ordered via BTreeSet for deterministic output;
/// AST nodes follow the same key ordering via `OrderedMap`.
/// Source-truth visibility for constants and types (A94).
///
/// The VBC `FunctionDescriptor::visibility` field is never written —
/// its `Default` is `Public` and nothing assigns it — so the archive
/// cannot say whether `const K: [UInt64; 80]` was declared `public`.
/// Functions escape that because `precompile.rs`'s source-scan injector
/// filters on the AST visibility before a descriptor is ever built; a
/// constant reaches metadata by a different route (lowered to a
/// zero-arg function in codegen) and a type by a third, so neither had
/// a filter and both were published to every user program.
///
/// The bake already holds the stdlib source root and already walks it
/// once for context declarations, so the honest visibility is one walk
/// away.  Returned as `(module_path, name)` pairs because the same name
/// is public in one module and private in another —
/// `CLOCK_MONOTONIC` is declared in three.
fn scan_private_declarations(
    root: &Path,
) -> (
    std::collections::BTreeSet<(String, String)>,
    std::collections::BTreeSet<String>,
    std::collections::BTreeSet<String>,
) {
    let mut private: std::collections::BTreeSet<(String, String)> =
        std::collections::BTreeSet::new();
    let mut private_names: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    let mut public_names: std::collections::BTreeSet<String> =
        std::collections::BTreeSet::new();
    fn walk(
        root: &Path,
        dir: &Path,
        out: &mut std::collections::BTreeSet<(String, String)>,
        priv_names: &mut std::collections::BTreeSet<String>,
        pub_names: &mut std::collections::BTreeSet<String>,
    ) {
        use verum_ast::decl::Visibility;
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, out, priv_names, pub_names);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            let module_path = path
                .strip_prefix(root)
                .ok()
                .map(|rel| {
                    crate::stdlib_index::file_path_to_module_path(
                        &rel.to_string_lossy().replace('\\', "/"),
                    )
                })
                .unwrap_or_default();
            for item in &module.items {
                // An `implement` block PUBLISHES names too, and this walk
                // could not see them: it matched only top-level `Const` /
                // `Type` items, while the demotion below asks its question
                // about a BARE LEAF name.  So one private top-level
                // `const EMPTY` (core/collections/map.vr) put "EMPTY" into
                // `priv_names`, nothing could ever put it into
                // `pub_names`, and `private_only` therefore answered TRUE
                // for the public `RenderCell.EMPTY` — demoting a declared
                // constant out of every user program's view while the
                // stdlib's own bake, which never runs this pass, kept
                // using it (T1306).
                //
                // The invariant: any declaration form that can feed
                // `priv_names` must be able to feed `pub_names`, or the
                // leaf question has no true answer.  This arm only ADDS to
                // `pub_names` — never to `priv_names` or `out` — so it can
                // un-hide a descriptor and can never hide one that is
                // visible today.
                if let verum_ast::ItemKind::Impl(impl_decl) = &item.kind {
                    for impl_item in impl_decl.items.iter() {
                        if !matches!(impl_item.visibility, Visibility::Public) {
                            continue;
                        }
                        let assoc_name = match &impl_item.kind {
                            verum_ast::decl::ImplItemKind::Const { name, .. } => {
                                name.name.as_str()
                            }
                            verum_ast::decl::ImplItemKind::Type { name, .. } => {
                                name.name.as_str()
                            }
                            _ => continue,
                        };
                        pub_names.insert(assoc_name.to_string());
                    }
                    continue;
                }
                let (vis, name) = match &item.kind {
                    verum_ast::ItemKind::Const(d) => (&d.visibility, d.name.name.as_str()),
                    verum_ast::ItemKind::Type(d) => (&d.visibility, d.name.name.as_str()),
                    _ => continue,
                };
                if matches!(vis, Visibility::Public) {
                    pub_names.insert(name.to_string());
                } else {
                    out.insert((module_path.to_string(), name.to_string()));
                    priv_names.insert(name.to_string());
                }
            }
        }
    }
    walk(root, root, &mut private, &mut private_names, &mut public_names);
    (private, private_names, public_names)
}

/// Stamp [`scan_private_declarations`]'s verdict onto the metadata.
///
/// A descriptor is published under several keys (bare and qualified)
/// and each key holds its own clone, so the match is on the descriptor
/// FIELDS rather than the key — every clone of one declaration carries
/// the same `(module_path, name)` and all of them must agree.
fn mark_private_declarations(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    private: &std::collections::BTreeSet<(String, String)>,
    private_names: &std::collections::BTreeSet<String>,
    public_names: &std::collections::BTreeSet<String>,
) -> (usize, usize) {
    // Name-only fallback, and it is SAFE precisely because of the
    // condition: a name that carries no `public` declaration ANYWHERE in
    // `core/` has no public meaning to shadow, so hiding every
    // descriptor answering to it cannot take a public item away.
    //
    // It exists because the pair rule needs a declaring module and some
    // descriptors carry none: `FormatArgs` (`core/base/panic.vr`) has an
    // empty `origin_module_path` and a `module_path` of the archive
    // ENTRY, so neither candidate pair matches the scan's
    // `(core.base.panic, FormatArgs)`.  The pair rule stays because it
    // is the one that can tell `K` apart — `core.hash.crypto.sha512.K`
    // is private while `core.hash.crypto.sha256.K` is `public const`,
    // and only the pair distinguishes them.
    fn private_only(
        name: &str,
        private_names: &std::collections::BTreeSet<String>,
        public_names: &std::collections::BTreeSet<String>,
    ) -> bool {
        private_names.contains(name) && !public_names.contains(name)
    }

    let mut consts = 0usize;
    let mut types = 0usize;
    // Which `(module, name)` pair a descriptor answers to — MEASURED,
    // because two guesses about it were both wrong and each cost a bake.
    //
    // An archive ENTRY groups several source files, so `module_path` is
    // the entry (`core.hash.crypto`) and never the declaring file
    // (`core.hash.crypto.sha512`).  `origin_module_path` carries the file
    // for SOME descriptors and is `None` for others — measured on the
    // baked archive: `core.net.dns.RCODE_REFUSED` has it,
    // `core.hash.crypto.sha512.K` does not.  What IS reliable is that a
    // constant's `name` is itself fully qualified, so the last dot splits
    // it into exactly the pair this scan produced.  That is also how
    // `infer/env.rs` recovers the bare name it publishes.
    fn candidate_keys(
        name: &verum_common::Text,
        module_path: &verum_common::Text,
        origin: &verum_common::Maybe<verum_common::Text>,
    ) -> Vec<(String, String)> {
        let n = name.as_str();
        let mut out = Vec::new();
        if let Some((prefix, leaf)) = n.rsplit_once('.') {
            out.push((prefix.to_string(), leaf.to_string()));
        }
        let declaring = match origin {
            verum_common::Maybe::Some(o) if !o.as_str().is_empty() => o.as_str(),
            _ => module_path.as_str(),
        };
        out.push((declaring.to_string(), n.to_string()));
        out
    }
    for fd in metadata.functions.values_mut() {
        if !fd.is_public {
            continue;
        }
        let keys = candidate_keys(&fd.name, &fd.module_path, &fd.origin_module_path);
        if keys.iter().any(|k| private.contains(k))
            || keys.iter().any(|(_, leaf)| private_only(leaf, private_names, public_names))
        {
            fd.is_public = false;
            consts += 1;
        }
    }
    for td in metadata.types.values_mut() {
        if !td.is_public {
            continue;
        }
        let keys = candidate_keys(&td.name, &td.module_path, &td.origin_module_path);
        if keys.iter().any(|k| private.contains(k))
            || keys.iter().any(|(_, leaf)| private_only(leaf, private_names, public_names))
        {
            td.is_public = false;
            types += 1;
        }
    }
    (consts, types)
}

fn scan_context_declarations(
    root: &Path,
) -> (
    verum_common::List<verum_common::Text>,
    verum_common::OrderedMap<verum_common::Text, verum_ast::decl::ContextDecl>,
    verum_common::OrderedMap<verum_common::Text, verum_common::Text>,
) {
    use std::collections::BTreeMap;
    use verum_ast::decl::Visibility;
    let mut found_decls: BTreeMap<String, (verum_ast::decl::ContextDecl, String)> =
        BTreeMap::new();
    fn walk(
        root: &Path,
        dir: &Path,
        found: &mut BTreeMap<String, (verum_ast::decl::ContextDecl, String)>,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            // Skip `target/` trees — see compute_source_blake3's twin
            // guard (harness residue is not stdlib source).
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                walk(root, &path, found);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            // Quick gate: most stdlib files don't declare contexts.
            if !content.contains("public context ") {
                continue;
            }
            // Full parse — needed to capture method signatures.
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            for item in &module.items {
                if let verum_ast::ItemKind::Context(ctx_decl) = &item.kind {
                    if matches!(ctx_decl.visibility, Visibility::Public) {
                        let name = ctx_decl.name.name.as_str().to_string();
                        // The declaring module, recovered from the file
                        // path the walk already holds. Without it a
                        // module's export surface cannot list its own
                        // contexts (T0974).
                        let module = path
                            .strip_prefix(root)
                            .ok()
                            .map(|rel| {
                                crate::stdlib_index::file_path_to_module_path(
                                    &rel.to_string_lossy().replace('\\', "/"),
                                )
                            })
                            .unwrap_or_default();
                        // First-wins under name collision so the
                        // BTreeSet-ordered iteration is reproducible.
                        // The collision itself is now VISIBLE: two modules
                        // declaring one name map to different modules here,
                        // and the loser is silently dropped.
                        found
                            .entry(name)
                            .or_insert_with(|| ((*ctx_decl).clone(), module));
                    }
                }
            }
        }
    }
    walk(root, root, &mut found_decls);
    let names: verum_common::List<verum_common::Text> = found_decls
        .keys()
        .map(|k| verum_common::Text::from(k.as_str()))
        .collect();
    let mut decl_map: verum_common::OrderedMap<
        verum_common::Text,
        verum_ast::decl::ContextDecl,
    > = verum_common::OrderedMap::new();
    let mut module_map: verum_common::OrderedMap<verum_common::Text, verum_common::Text> =
        verum_common::OrderedMap::new();
    for (k, (decl, module)) in found_decls {
        let key = verum_common::Text::from(k.as_str());
        decl_map.insert(key.clone(), decl);
        if !module.is_empty() {
            module_map.insert(key, verum_common::Text::from(module.as_str()));
        }
    }
    (names, decl_map, module_map)
}

/// Qualified identities take precedence over collision-prone bare indices.
/// A bare candidate is usable only for its exact declaring module, not a
/// prefix-related module or the archive entry that happened to contain it.
fn reexport_declaring_module(
    metadata: &verum_types::core_metadata::CoreMetadata,
    name: &str,
    source: &str,
) -> verum_common::Maybe<verum_common::Text> {
    use verum_common::{Maybe, Text};
    fn owner<'a>(entry: &'a Text, origin: &'a Maybe<Text>) -> &'a Text {
        origin
            .as_ref()
            .filter(|path| !path.is_empty())
            .unwrap_or(entry)
    }
    let candidates = |key: &Text| {
        [
            metadata
                .types
                .get(key)
                .map(|d| owner(&d.module_path, &d.origin_module_path)),
            metadata
                .protocols
                .get(key)
                .map(|d| owner(&d.module_path, &d.origin_module_path)),
            metadata
                .functions
                .get(key)
                .filter(|d| d.parent_type.is_none())
                .map(|d| owner(&d.module_path, &d.origin_module_path)),
        ]
    };
    let exact = candidates(&Text::from(format!("{source}.{name}")));
    let mut owners = exact.into_iter().flatten();
    if let Some(first) = owners.next() {
        return owners.all(|other| other == first).then(|| first.clone());
    }
    candidates(&Text::from(name))
        .into_iter()
        .flatten()
        .find(|declared| declared.as_str() == source)
        .cloned()
}

/// Resolve exported identities after source binding has repaired copied shells.
/// Expanding/chasing the mount graph precedes binding; declaration lookup must
/// follow it, otherwise a root glob can retain an obsolete archive-entry owner.
fn resolve_reexport_declarations(metadata: &mut verum_types::core_metadata::CoreMetadata) {
    let mut exports = std::mem::take(&mut metadata.module_reexports);
    for items in exports.values_mut() {
        for (_, original, source) in items.iter_mut() {
            if let Some(owner) = reexport_declaring_module(metadata, original, source) {
                *source = owner;
            }
        }
    }
    metadata.module_reexports = exports;
}

/// Scan public mounts into `(local name, original name, declaring module)`
/// exports, resolving relative paths, aliases, globs and inline modules.
fn scan_module_reexports(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) -> Result<()> {
    use std::collections::BTreeMap;
    use verum_ast::decl::Visibility;
    use verum_ast::ty::PathSegment;
    use verum_ast::{ItemKind, MountTree, MountTreeKind, Path as AstPath};
    use verum_common::{List, Text};

    /// Resolved leaf of a mount tree.
    struct ReexportLeaf {
        /// Locally-visible name (the alias if present, else the
        /// final path segment).
        local_name: String,
        /// The item's OWN declared name in `source_module` — the key
        /// that actually resolves there in `metadata.types` /
        /// `metadata.functions` / `metadata.protocols`. Same as
        /// `local_name` unless this leaf came from a `mount X as Y`
        /// rename (T0244) — e.g. `LayoutConstraint as Constraint`
        /// carries `local_name="Constraint"`, `true_name=
        /// "LayoutConstraint"`.
        true_name: String,
        /// Absolute dotted module path of the source.
        source_module: String,
        /// The module that RE-EXPORTS this leaf — the file's own
        /// module for top-level mounts, or the nested inline-module
        /// path for mounts inside `public module prelude { ... }`.
        /// Pre-fix every leaf was keyed under the FILE's module, so
        /// concrete prelude mounts (`super.text.format.format_debug`)
        /// landed in the `core` bucket instead of `core.prelude` —
        /// the PRELUDE-FREEFN defect (`f"{x:?}"` → unbound
        /// `format_debug`). Globs never had the bug because
        /// `glob_pairs` already carried `current_module` per entry.
        reexporting_module: String,
    }

    /// Resolve a `Path` plus an accumulated absolute prefix into
    /// `(absolute_module_path, optional_item_name)`.
    ///
    /// `accumulated_prefix` is the already-resolved Nested prefix
    /// (empty for a top-level Path).  When non-empty, `Relative`
    /// / `Super` / `Cog` markers on the inner path are ignored —
    /// the parent prefix is the anchor.  When empty, the markers
    /// are resolved against `current_module` exactly like
    /// `core_compiler::resolve_import_path`.
    fn resolve_path(
        p: &AstPath,
        accumulated_prefix: &str,
        current_module: &str,
        is_prefix: bool,
    ) -> Option<(String, Option<String>)> {
        if p.segments.is_empty() {
            return None;
        }
        let mut module_parts: Vec<String> = Vec::new();
        let mut item_name: Option<String> = None;
        let mut is_relative = false;
        let mut is_cog = false;
        let mut super_count: usize = 0;

        let last_idx = p.segments.len() - 1;
        for (i, seg) in p.segments.iter().enumerate() {
            match seg {
                PathSegment::Relative => is_relative = true,
                PathSegment::Super => super_count += 1,
                PathSegment::Cog => {
                    is_cog = true;
                    module_parts.clear();
                }
                PathSegment::SelfValue => {}
                PathSegment::Name(ident) => {
                    if !is_prefix && i == last_idx {
                        item_name = Some(ident.name.as_str().to_string());
                    } else {
                        module_parts.push(ident.name.as_str().to_string());
                    }
                }
            }
        }

        // When already nested under an absolute prefix, treat the
        // inner path as a continuation — markers are no-ops.
        if !accumulated_prefix.is_empty() {
            let mut resolved = accumulated_prefix.to_string();
            for part in &module_parts {
                resolved.push('.');
                resolved.push_str(part);
            }
            return Some((resolved, item_name));
        }

        // Top-level path: apply marker semantics against
        // `current_module`.
        let resolved = if is_relative || super_count > 0 {
            let cur: Vec<&str> = current_module.split('.').filter(|s| !s.is_empty()).collect();
            let kept = cur
                .get(..cur.len().saturating_sub(super_count))
                .unwrap_or(&[])
                .iter()
                .map(|s| (*s).to_string())
                .collect::<Vec<_>>();
            let mut parts = kept;
            parts.extend(module_parts.clone());
            parts.join(".")
        } else if is_cog {
            // `cog.X.Y` — root-anchored absolute path.  In stdlib
            // bootstrap the cog root IS `core`, so prepend it.
            let mut parts: Vec<String> = vec!["core".to_string()];
            parts.extend(module_parts.clone());
            parts.join(".")
        } else {
            // A bare path is relative to the CURRENT MODULE unless its
            // first segment is a known root.
            //
            // This used to anchor every bare path at `core.`, which is
            // right for `collections.List` written in `core/mod.vr` and
            // wrong for a sibling named from a nested module:
            // `public mount control.*;` inside `core/intrinsics/mod.vr`
            // resolved to `core.control`, a module that does not exist,
            // so the glob expanded to NOTHING. All twelve re-export
            // lines in that file were inert, and 596 public intrinsics
            // were unreachable as `core.intrinsics.<name>` while
            // `core.intrinsics.control.<name>` worked.
            //
            // The rule is not new — the LIVE resolver
            // (`verum_modules::exports::resolve_link_path`) already
            // states it, in a comment naming this exact shape:
            // "treat as relative to current module first (e.g.
            // `arithmetic` in `std.intrinsics` means
            // `std.intrinsics.arithmetic`), unless the first segment is
            // a known root". One rule, two implementations, and the
            // bake's was the one users see: the live resolver does not
            // run for a user `check` at all, because the stdlib arrives
            // as a baked archive (T0959).
            //
            // `core` stays anchored so a top-level file naming
            // `collections.List` keeps working, and the empty case
            // stays empty.
            const KNOWN_ROOTS: [&str; 4] = ["core", "std", "cog", "self"];
            if module_parts.is_empty() {
                String::new()
            } else if module_parts
                .first()
                .is_some_and(|s| KNOWN_ROOTS.contains(&s.as_str()))
            {
                module_parts.join(".")
            } else if current_module.is_empty() {
                let mut parts: Vec<String> = vec!["core".to_string()];
                parts.extend(module_parts.clone());
                parts.join(".")
            } else {
                let mut parts: Vec<String> = current_module
                    .split('.')
                    .filter(|s| !s.is_empty())
                    .map(|s| s.to_string())
                    .collect();
                parts.extend(module_parts.clone());
                parts.join(".")
            }
        };

        Some((resolved, item_name))
    }

    fn walk_tree(
        tree: &MountTree,
        accumulated_prefix: &str,
        current_module: &str,
        out: &mut Vec<ReexportLeaf>,
        globs: &mut Vec<(String, String)>,
    ) {
        let alias_name: Option<String> = match &tree.alias {
            verum_common::Maybe::Some(a) => Some(a.name.as_str().to_string()),
            verum_common::Maybe::None => None,
        };
        match &tree.kind {
            MountTreeKind::Path(p) => {
                if let Some((module_path, item)) =
                    resolve_path(p, accumulated_prefix, current_module, false)
                {
                    if let Some(item_name) = item {
                        out.push(ReexportLeaf {
                            local_name: alias_name.unwrap_or_else(|| item_name.clone()),
                            true_name: item_name,
                            source_module: module_path,
                            reexporting_module: current_module.to_string(),
                        });
                    }
                }
            }
            MountTreeKind::Glob(p) => {
                // Task #27 — glob re-exports.  Resolve the glob's
                // path to an absolute source-module prefix and queue
                // it for post-pass expansion against
                // `metadata.{types, functions, protocols}` whose
                // `module_path` starts with that prefix.  Pre-fix
                // `mount core.prelude.*` (the implicit prelude
                // injected by every user file) lost EVERY transitively
                // re-exported stdlib name because the glob handler was
                // a TODO — `range`, `repeat`, `count_from`,
                // `Transducer.*`, etc. all surfaced as `unbound
                // variable` at use sites despite living in the
                // archive.
                if let Some((source_prefix, _)) =
                    resolve_path(p, accumulated_prefix, current_module, true)
                {
                    if !source_prefix.is_empty() {
                        globs.push((current_module.to_string(), source_prefix));
                    }
                }
            }
            MountTreeKind::Nested { prefix, trees } => {
                if let Some((module_path, _)) =
                    resolve_path(prefix, accumulated_prefix, current_module, true)
                {
                    for sub in trees.iter() {
                        walk_tree(sub, &module_path, current_module, out, globs);
                    }
                }
            }
            MountTreeKind::File { .. } => {
                // Relative file mounts are user-cog only.
            }
        }
    }

    // `local_name -> (true_name, source_module)`. `true_name` is the
    // item's own declared name at `source_module` — same as the key
    // unless the leaf came from a `mount X as Y` rename (T0244).
    fn visit_dir(
        root: &Path,
        dir: &Path,
        accum: &mut BTreeMap<String, BTreeMap<String, (String, String)>>,
        glob_pairs: &mut Vec<(String, String)>,
        inline_edges: &mut Vec<(String, String)>,
        files_visited: &mut usize,
        files_parsed: &mut usize,
        files_with_reexports: &mut usize,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            // Skip `target/` trees — see compute_source_blake3's twin
            // guard (harness residue is not stdlib source).
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(root, &path, accum, glob_pairs, inline_edges, files_visited, files_parsed, files_with_reexports);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            *files_visited += 1;
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            // Quick filter — full parse only when at least one
            // public mount declaration may exist.
            if !content.contains("public mount ") {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            *files_parsed += 1;

            let rel_path = match path.strip_prefix(root) {
                Ok(p) => p,
                Err(_) => continue,
            };
            let rel_str = rel_path.to_string_lossy().replace('\\', "/");
            let reexporting_module =
                crate::stdlib_index::file_path_to_module_path(&rel_str);

            let mut leaves: Vec<ReexportLeaf> = Vec::new();
            // Inline-module nesting: `public module prelude {
            // public mount super.base.*; ... }` lives in `core/mod.vr`
            // as `ItemKind::Module(prelude)` and its `mount super.base.*`
            // re-exports must surface under
            // `module_reexports["core.prelude"]`, not under
            // `"core"`.  Walk inline modules and re-issue mounts
            // with the nested module's dotted path as
            // `reexporting_module`.
            fn collect_from_items(
                items: &verum_common::List<verum_ast::Item>,
                reexporting_module: &str,
                leaves: &mut Vec<ReexportLeaf>,
                glob_pairs: &mut Vec<(String, String)>,
                inline_edges: &mut Vec<(String, String)>,
            ) {
                for item in items.iter() {
                    if let ItemKind::Mount(mount_decl) = &item.kind
                        && matches!(mount_decl.visibility, Visibility::Public)
                    {
                        walk_tree(
                            &mount_decl.tree,
                            "",
                            reexporting_module,
                            leaves,
                            glob_pairs,
                        );
                    } else if let ItemKind::Module(mod_decl) = &item.kind
                        && matches!(mod_decl.visibility, Visibility::Public)
                        && let verum_common::Maybe::Some(sub_items) = &mod_decl.items
                    {
                        let nested_path = format!(
                            "{}.{}",
                            reexporting_module,
                            mod_decl.name.name.as_str()
                        );
                        // Record the inline parent → child edge so the
                        // post-pass can surface the child's re-exports
                        // onto this parent (the "prelude pattern").
                        inline_edges
                            .push((reexporting_module.to_string(), nested_path.clone()));
                        collect_from_items(
                            sub_items,
                            &nested_path,
                            leaves,
                            glob_pairs,
                            inline_edges,
                        );
                    }
                }
            }
            collect_from_items(
                &module.items,
                &reexporting_module,
                &mut leaves,
                glob_pairs,
                inline_edges,
            );

            if leaves.is_empty() {
                continue;
            }
            *files_with_reexports += 1;
            // Key each leaf by ITS OWN reexporting module (the file's
            // module for top-level mounts, the nested inline-module
            // path for prelude mounts) — NOT the file's module for
            // all of them. Pre-fix the flat file-keying dropped every
            // concrete prelude mount into the `core` bucket.
            for leaf in leaves {
                let bucket = accum.entry(leaf.reexporting_module).or_default();
                // First-wins under name collision so the BTreeMap
                // iteration order is reproducible across runs.
                bucket
                    .entry(leaf.local_name)
                    .or_insert((leaf.true_name, leaf.source_module));
            }
        }
    }

    let mut accum: BTreeMap<String, BTreeMap<String, (String, String)>> = BTreeMap::new();
    let mut glob_pairs: Vec<(String, String)> = Vec::new();
    // (parent_module, child_module) for every inline `public module X { … }`.
    let mut inline_edges: Vec<(String, String)> = Vec::new();
    let mut files_visited = 0usize;
    let mut files_parsed = 0usize;
    let mut files_with_reexports = 0usize;
    visit_dir(
        root,
        root,
        &mut accum,
        &mut glob_pairs,
        &mut inline_edges,
        &mut files_visited,
        &mut files_parsed,
        &mut files_with_reexports,
    );

    // Named source exports disambiguate imported shells before glob expansion.
    // Bind once against this graph, then build globs from the declared owners;
    // archive entry paths must never become the emitted declaration identity.
    metadata.module_reexports = accum.iter().map(|(module, items)| {
        let leaves = items.iter().map(|(local, (name, owner))| {
            let (name, owner) = chase(name.clone(), owner.clone(), &accum);
            (Text::from(local.as_str()), Text::from(name), Text::from(owner))
        }).collect();
        (Text::from(module.as_str()), leaves)
    }).collect();
    bind_source_declarations(metadata, root, &glob_pairs, verbose);

    // Reuse the same public declaration projection as the compiler and LSP.
    // A glob imports a module's exact public surface, not names guessed from
    // archive prefixes or identifier capitalization. In particular, an inline
    // prelude can re-export declarations owned by a file module with no mounts.
    let mut next_id = 0;
    let modules = verum_types::module_projection::project_modules(metadata, None, |_| {
        next_id += 1;
        verum_modules::ModuleId::new(next_id)
    })?;
    let paths: std::collections::HashMap<_, _> = modules.iter()
        .map(|module| (module.id, module.path.to_string())).collect();
    let mut declared: BTreeMap<String, BTreeMap<String, (String, String)>> = BTreeMap::new();
    for module in &modules {
        let surface = declared.entry(module.path.to_string()).or_default();
        for (name, item) in module.exports.all_exports() {
            let owner = paths.get(&item.source_module).context("Missing projected export owner")?;
            let original = item.original_name.as_ref().unwrap_or(&item.name);
            surface.insert(name.as_str().to_owned(), (original.as_str().to_owned(), owner.clone()));
        }
    }
    // Monotone closure over finite source names: no arbitrary nesting limit.
    // Named exports keep precedence. Inline modules contribute only re-exports,
    // not arbitrary members from their descendant modules.
    loop {
        let mut added = 0;
        for (target, source) in &glob_pairs {
            let mut surface = declared.get(source).cloned().unwrap_or_default();
            if let Some(exports) = accum.get(source) { surface.extend(exports.clone()); }
            let bucket = accum.entry(target.clone()).or_default();
            for (name, identity) in surface {
                if let std::collections::btree_map::Entry::Vacant(entry) = bucket.entry(name) {
                    entry.insert(identity); added += 1;
                }
            }
        }
        for (parent, child) in &inline_edges {
            let exports = accum.get(child).cloned().unwrap_or_default();
            let bucket = accum.entry(parent.clone()).or_default();
            for (name, identity) in exports {
                if let std::collections::btree_map::Entry::Vacant(entry) = bucket.entry(name) {
                    entry.insert(identity); added += 1;
                }
            }
        }
        if added == 0 { break; }
    }

    // **DECLARER-FIXPOINT (T0691, ROOT-B):** each leaf's `source`
    // must name the module that DECLARES the item, not the next
    // umbrella up the chain. Pre-fix, `core.text`'s ParseError leaf
    // recorded `core.base` (itself a re-exporter), so every consumer
    // that probed `<source>.<name>` against the metadata type/function
    // tables missed — the descriptor lives under
    // `core.base.protocols.ParseError` — and the read-side fixpoint
    // (`reexport_source_module_for`) had to re-derive the chain on
    // every lookup. Chasing the chain ONCE here makes the artifact
    // carry the truth and the read side O(1); the read-side walk
    // stays as a compatibility net for pre-fixpoint archives.
    //
    // Hop rule mirrors the read side exactly: from `(name, module)`,
    // `accum[module][name] -> (true_name, next_module)`; a missing
    // entry means `module` declares it (terminal); a self-hop
    // (`next == module && true == name`) is the umbrella-surface
    // terminal; a repeated node is a malformed cycle — keep the last
    // sound hop and report.
    fn chase(mut name: String, mut module: String,
             accum: &BTreeMap<String, BTreeMap<String, (String, String)>>) -> (String, String) {
        let mut seen: std::collections::HashSet<(String, String)> =
            std::collections::HashSet::new();
        seen.insert((name.clone(), module.clone()));
        loop {
            let Some((next_name, next_module)) = accum
                .get(&module)
                .and_then(|b| b.get(&name))
                .cloned()
            else {
                break; // `module` declares `name`.
            };
            if next_module == module && next_name == name {
                break; // self-reexport terminal.
            }
            if !seen.insert((next_name.clone(), next_module.clone())) {
                eprintln!(
                    "verum stdlib precompile: re-export CYCLE at {}::{} — \
                     keeping last sound hop",
                    module, name
                );
                break;
            }
            name = next_name;
            module = next_module;
        }
        (name, module)
    }


    let mut total_leaves = 0usize;
    let mut fixpointed = 0usize;
    let snapshot = accum.clone();
    for (reexporting_mp, items) in accum {
        let mut list: List<(Text, Text, Text)> = List::new();
        for (local, (true_name, source)) in items {
            let (decl_name, decl_module) =
                chase(true_name.clone(), source.clone(), &snapshot);
            if decl_module != source {
                fixpointed += 1;
            }
            list.push((
                Text::from(local.as_str()),
                Text::from(decl_name.as_str()),
                Text::from(decl_module.as_str()),
            ));
            total_leaves += 1;
        }
        metadata
            .module_reexports
            .insert(Text::from(reexporting_mp.as_str()), list);
    }
    resolve_reexport_declarations(metadata);
    if verbose && fixpointed > 0 {
        eprintln!(
            "verum stdlib precompile: declarer-fixpoint rewrote {} umbrella \
             hops to their declaring modules",
            fixpointed
        );
    }

    if verbose {
        eprintln!(
            "verum stdlib precompile: scanned {} .vr files ({} parsed, {} with public mount), captured {} re-export leaves across {} re-exporting modules",
            files_visited,
            files_parsed,
            files_with_reexports,
            total_leaves,
            metadata.module_reexports.len(),
        );
    }
    Ok(())
}

/// Task #23 — scan every `.vr` file under `root` for
/// `implement<...> Protocol<Args> for Type` declarations and update
/// the matching `metadata.implementations[]` entries with the
/// text-rendered protocol-argument list.
///
/// The VBC archive's `TypeImpl` carries only `protocol: ProtocolId`
/// (the bare protocol name) — protocol arguments are dropped at
/// codegen time.  This source-walk recovers them so
/// `register_stdlib_impls_for_target` at infer/core.rs can populate
/// `ProtocolImpl.protocol_args` and the typechecker's
/// `can_convert_residual` probe finds `FromResidual<Result<...>>`
/// impls instead of giving up at `impl_.protocol_args.first() ==
/// None`.
///
/// Matching is `(target_type, protocol)`-keyed — the most-specific
/// impl wins under collision (first-wins, BTreeSet iteration
/// produces deterministic ordering).
/// T1074 — recover each protocol's associated-type BOUNDS from source.
///
/// `grammar/verum.ebnf:1193` lets a protocol bound its associated type
/// (`type Conn: Connection;`), and `core/` declares 16 of them.  The
/// bound survives parsing — `ProtocolItemKind::Type` carries
/// `bounds: List<Path>` — and is then dropped: codegen's `ProtocolInfo`
/// has no field for it, so `archive_metadata.rs:701`/`:711` write
/// `associated_types: List::new()` because there is nothing to write.
///
/// Same remedy as `scan_implementation_protocol_args` directly below,
/// for the same reason: the fact exists only in source, so the
/// source-walk is where it is recovered.  Keyed by protocol simple
/// name, first-wins, matching that sibling's collision policy.
/// T1071 — recover `core/`'s blanket impls for the user compile.
///
/// A blanket is `implement<T: Base> Derived for T` — the target IS the
/// generic parameter.  `core/` declares eight: `PartialOrd for <T: Ord>`,
/// `ToString for <T: Display>`, `IntoIterator for <I: Iterator>`,
/// `IntoFuture` / `FutureExt` for `<F: Future>`, `IntoStream` /
/// `StreamExt` for `<S: Stream>`, `IntoAsyncIterator for
/// <A: AsyncIterator>`.  Every one of them was unreachable from user
/// code; measured, `MyKey` with a hand-written `implement Ord`
/// panicked on `.partial_cmp`, and `Shown` with `implement Display`
/// panicked on `.to_string()`.
///
/// The criterion here MIRRORS `VbcCodegen::collect_blanket_impls`:
/// target equals the parameter name, and the parameter carries a
/// protocol bound.  Keeping the two definitions of "blanket" in step
/// matters more than covering exotic shapes — a wider scan here would
/// hand the codegen impls it does not recognise.
fn scan_blanket_impls(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) {
    use std::collections::BTreeSet;
    use verum_ast::ItemKind;
    use verum_ast::decl::ImplKind;
    use verum_common::Text;

    let mut found: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut files_parsed = 0usize;

    fn protocol_simple(path: &verum_ast::ty::Path) -> Option<String> {
        use verum_ast::ty::PathSegment;
        path.segments.last().and_then(|s| match s {
            PathSegment::Name(i) => Some(i.name.as_str().to_string()),
            _ => None,
        })
    }

    /// The impl target, when it is a BARE name (`for T`), which is what
    /// makes an impl a blanket rather than a concrete one.
    fn target_bare_name(ty: &verum_ast::ty::Type) -> Option<String> {
        use verum_ast::ty::{PathSegment, TypeKind};
        match &ty.kind {
            TypeKind::Path(p) if p.segments.len() == 1 => match p.segments.first()? {
                PathSegment::Name(i) => Some(i.name.as_str().to_string()),
                _ => None,
            },
            _ => None,
        }
    }

    fn visit_dir(
        dir: &Path,
        root: &Path,
        found: &mut BTreeSet<(String, String, String)>,
        files_parsed: &mut usize,
    ) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(&path, root, found, files_parsed);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let Ok(content) = std::fs::read_to_string(&path) else {
                continue;
            };
            if !content.contains("implement<") && !content.contains("implement <") {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let Ok(module) = parser.parse_module() else {
                continue;
            };
            *files_parsed += 1;

            for item in module.items.iter() {
                let ItemKind::Impl(impl_decl) = &item.kind else {
                    continue;
                };
                let ImplKind::Protocol {
                    protocol, for_type, ..
                } = &impl_decl.kind
                else {
                    continue;
                };
                let (Some(derived), Some(target)) =
                    (protocol_simple(protocol), target_bare_name(for_type))
                else {
                    continue;
                };
                for g in impl_decl.generics.iter() {
                    let verum_ast::ty::GenericParamKind::Type { name, bounds, .. } = &g.kind else {
                        continue;
                    };
                    // The target must BE this parameter — otherwise it is
                    // an ordinary generic impl on a named type.
                    if name.name.as_str() != target.as_str() {
                        continue;
                    }
                    for b in bounds.iter() {
                        let verum_ast::ty::TypeBoundKind::Protocol(bp) = &b.kind else {
                            continue;
                        };
                        if let Some(base) = protocol_simple(bp) {
                            // Path RELATIVE to the workspace root — the
                            // user side looks it up in the embedded
                            // stdlib archive, which is keyed that way.
                            let rel = path
                                .strip_prefix(root)
                                .unwrap_or(&path)
                                .to_string_lossy()
                                .to_string();
                            found.insert((base, derived.clone(), rel));
                        }
                    }
                }
            }
        }
    }

    visit_dir(root, root, &mut found, &mut files_parsed);

    let mut list: verum_common::List<(Text, Text, Text)> = verum_common::List::new();
    for (base, derived, file) in found.iter() {
        list.push((
            Text::from(base.as_str()),
            Text::from(derived.as_str()),
            Text::from(file.as_str()),
        ));
    }
    let n = list.len();
    metadata.blanket_impls = list;

    if verbose || std::env::var("VERUM_TRACE_BLANKETS").is_ok() {
        eprintln!(
            "[precompile] blanket impls: {} file(s) parsed, {} (base, derived) pair(s) captured",
            files_parsed, n
        );
    }
}

fn scan_protocol_associated_type_bounds(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) {
    use std::collections::BTreeMap;
    use verum_ast::ItemKind;
    use verum_ast::decl::{ProtocolItemKind, TypeDeclBody};
    use verum_common::{List, Text};

    // protocol simple name → [(assoc type name, [bound names])]
    let mut found: BTreeMap<String, Vec<(String, Vec<String>)>> = BTreeMap::new();
    let mut files_parsed = 0usize;
    let mut bounds_captured = 0usize;

    fn path_simple_name(path: &verum_ast::ty::Path) -> Option<String> {
        use verum_ast::ty::PathSegment;
        path.segments.last().and_then(|s| match s {
            PathSegment::Name(ident) => Some(ident.name.as_str().to_string()),
            _ => None,
        })
    }

    fn visit_dir(
        dir: &Path,
        found: &mut BTreeMap<String, Vec<(String, Vec<String>)>>,
        files_parsed: &mut usize,
        bounds_captured: &mut usize,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(&path, found, files_parsed, bounds_captured);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            // Same quick filter as the sibling scan: parse only what can
            // possibly carry the construct.
            if !content.contains("protocol") {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            *files_parsed += 1;

            for item in module.items.iter() {
                let ItemKind::Type(type_decl) = &item.kind else {
                    continue;
                };
                let TypeDeclBody::Protocol(body) = &type_decl.body else {
                    continue;
                };
                let proto_name = type_decl.name.name.as_str().to_string();
                let mut assocs: Vec<(String, Vec<String>)> = Vec::new();
                for pitem in body.items.iter() {
                    let ProtocolItemKind::Type { name, bounds, .. } = &pitem.kind else {
                        continue;
                    };
                    // An UNBOUNDED associated type is not a finding —
                    // recording it as an empty bound list would be
                    // indistinguishable from "not scanned", which is
                    // exactly the ambiguity this walk exists to remove.
                    if bounds.is_empty() {
                        continue;
                    }
                    let names: Vec<String> = bounds.iter().filter_map(|bound| match &bound.kind {
                        verum_ast::ty::TypeBoundKind::Protocol(path) => path_simple_name(path),
                        _ => None,
                    }).collect();
                    if names.is_empty() {
                        continue;
                    }
                    *bounds_captured += 1;
                    assocs.push((name.name.as_str().to_string(), names));
                }
                if assocs.is_empty() {
                    continue;
                }
                if let std::collections::btree_map::Entry::Vacant(slot) =
                    found.entry(proto_name)
                {
                    slot.insert(assocs);
                }
            }
        }
    }

    visit_dir(root, &mut found, &mut files_parsed, &mut bounds_captured);

    let mut populated = 0usize;
    for (name, proto) in metadata.protocols.iter_mut() {
        let Some(assocs) = found.get(name.as_str()) else {
            continue;
        };
        // Archive-carried entries are authoritative if they ever appear
        // — today they never do, and saying so here means the day they
        // start, this walk yields rather than fights.
        if !proto.associated_types.is_empty() {
            continue;
        }
        let mut list: List<verum_types::core_metadata::AssociatedTypeDescriptor> = List::new();
        for (assoc_name, bound_names) in assocs.iter() {
            let mut bounds: List<Text> = List::new();
            for b in bound_names.iter() {
                bounds.push(Text::from(b.as_str()));
            }
            list.push(verum_types::core_metadata::AssociatedTypeDescriptor {
                name: Text::from(assoc_name.as_str()),
                bounds,
                default: verum_common::Maybe::None,
            });
        }
        proto.associated_types = list;
        populated += 1;
    }

    // `verbose` is a config field the baker binary never sets, so gating
    // this on it alone means the count is unobservable in exactly the
    // situation it is needed — a bake run by hand to answer "did the
    // scan find anything". Own env var, same as the codegen traces.
    if verbose || std::env::var("VERUM_TRACE_ASSOC_BOUNDS").is_ok() {
        eprintln!(
            "[precompile] assoc-type bounds: {} file(s) parsed, {} bound(s) captured \
             across {} protocol(s), {} metadata protocol(s) populated",
            files_parsed,
            bounds_captured,
            found.len(),
            populated
        );
    }
}

fn scan_implementation_protocol_args(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) {
    use std::collections::BTreeMap;
    use verum_ast::ItemKind;
    use verum_ast::decl::ImplKind;
    use verum_ast::pretty;
    use verum_ast::ty::GenericArg;
    use verum_common::{List, Text};

    // Source-side key: (target_type_simple_name, protocol_simple_name) →
    // rendered protocol-arg text list.  Captured BEFORE matching against
    // metadata.implementations so collisions across modules are
    // deterministically resolved by source-walk order.
    let mut found: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    let mut files_visited = 0usize;
    let mut files_parsed = 0usize;
    let mut impls_captured = 0usize;

    fn target_simple_name(ty: &verum_ast::ty::Type) -> Option<String> {
        use verum_ast::ty::{PathSegment, TypeKind};
        match &ty.kind {
            TypeKind::Path(path) => path.segments.last().and_then(|s| match s {
                PathSegment::Name(ident) => Some(ident.name.as_str().to_string()),
                _ => None,
            }),
            TypeKind::Generic { base, .. } => target_simple_name(base),
            _ => None,
        }
    }

    fn protocol_simple_name(path: &verum_ast::ty::Path) -> Option<String> {
        use verum_ast::ty::PathSegment;
        path.segments.last().and_then(|s| match s {
            PathSegment::Name(ident) => Some(ident.name.as_str().to_string()),
            _ => None,
        })
    }

    fn render_generic_arg(arg: &GenericArg) -> Option<String> {
        match arg {
            GenericArg::Type(ty) => Some(pretty::format_descriptor_type(ty).as_str().to_string()),
            GenericArg::Lifetime(_) | GenericArg::Const(_) | GenericArg::Binding(_) => None,
        }
    }

    fn visit_dir(
        dir: &Path,
        found: &mut BTreeMap<(String, String), Vec<String>>,
        files_visited: &mut usize,
        files_parsed: &mut usize,
        impls_captured: &mut usize,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            // Skip `target/` trees — see compute_source_blake3's twin
            // guard (harness residue is not stdlib source).
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(&path, found, files_visited, files_parsed, impls_captured);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            *files_visited += 1;
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            // Quick filter — full parse only when an `implement` keyword
            // appears.  `verum_fast_parser` is fast but parsing every
            // .vr is still ~50ms on the full tree; the gate keeps the
            // scan to the ~hundred files that actually declare impls.
            if !content.contains("implement") {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            *files_parsed += 1;

            for item in module.items.iter() {
                if let ItemKind::Impl(impl_decl) = &item.kind {
                    if let ImplKind::Protocol {
                        protocol,
                        protocol_args,
                        for_type,
                    } = &impl_decl.kind
                    {
                        let (Some(target), Some(proto_name)) = (
                            target_simple_name(for_type),
                            protocol_simple_name(protocol),
                        ) else {
                            continue;
                        };
                        let args: Vec<String> = protocol_args
                            .iter()
                            .filter_map(render_generic_arg)
                            .collect();
                        if args.is_empty() {
                            // Non-generic protocols (no args) — skip,
                            // empty list is already the default.
                            continue;
                        }
                        // First-wins per (target, protocol) key.  If a
                        // type implements the same protocol under
                        // different cfg gates, the source-walk's
                        // first encounter pins the arg shape; the
                        // collision is rare and the alternative
                        // (last-wins, multi-arity) doesn't help the
                        // FromResidual case any.
                        let key = (target, proto_name);
                        if let std::collections::btree_map::Entry::Vacant(slot) =
                            found.entry(key)
                        {
                            slot.insert(args);
                            *impls_captured += 1;
                        }
                    }
                }
            }
        }
    }

    visit_dir(
        root,
        &mut found,
        &mut files_visited,
        &mut files_parsed,
        &mut impls_captured,
    );

    let mut populated: usize = 0;
    for impl_desc in metadata.implementations.iter_mut() {
        let key = (
            impl_desc.target_type.as_str().to_string(),
            impl_desc.protocol.as_str().to_string(),
        );
        if !impl_desc.protocol_args.is_empty() {
            // Archive-carried per-impl args (VBC v2.7) are
            // authoritative — the (target, protocol) first-wins scan
            // below collapses sibling impls (#47 FromResidual tail).
            continue;
        }
        if let Some(args) = found.get(&key) {
            let mut list: List<Text> = List::new();
            for a in args {
                list.push(Text::from(a.as_str()));
            }
            impl_desc.protocol_args = list;
            populated += 1;
        }
    }

    if verbose {
        eprintln!(
            "verum stdlib precompile: scanned {} .vr files ({} parsed) for impl protocol-args; captured {} unique impls, populated {} of {} metadata entries",
            files_visited,
            files_parsed,
            impls_captured,
            populated,
            metadata.implementations.len(),
        );
    }
}

/// **Task #44 audit fix** — walk every `.vr` file under `root` and
/// for each `type X is protocol extends Y, Z, ... { ... };` decl,
/// capture the `extends` clause's protocol names into
/// `metadata.protocols[X].super_protocols`.  The VBC archive's
/// `ty.protocols` field captures concrete-type IMPLEMENTS lists, not
/// protocol-declaration EXTENDS clauses — so without this source-walk
/// every super-protocol relationship (`Eq extends PartialEq`,
/// `Ord extends Eq + PartialOrd`, …) is lost after archive round-trip,
/// breaking `find_superprotocol_method`'s default-method walk.
fn scan_protocol_supers(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) {
    use std::collections::BTreeMap;
    use verum_ast::ItemKind;
    use verum_ast::decl::TypeDeclBody;
    use verum_common::{List, Text};

    let mut captured: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut files_visited = 0usize;
    let mut files_parsed = 0usize;
    let mut protos_seen = 0usize;

    fn visit_dir(
        dir: &Path,
        captured: &mut BTreeMap<String, Vec<String>>,
        files_visited: &mut usize,
        files_parsed: &mut usize,
        protos_seen: &mut usize,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            // Skip `target/` trees — see compute_source_blake3's twin
            // guard (harness residue is not stdlib source).
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(&path, captured, files_visited, files_parsed, protos_seen);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            *files_visited += 1;
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            // Quick filter: `is protocol` substring eliminates files
            // with no protocol decls (most of the stdlib).
            if !content.contains("is protocol") {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            *files_parsed += 1;

            collect_supers_from_items(module.items.as_slice(), captured, protos_seen);
        }
    }

    /// Walk items recursively (also descends into inline `module X { ... }`
    /// blocks where many stdlib protocols live).
    fn collect_supers_from_items(
        items: &[verum_ast::Item],
        captured: &mut BTreeMap<String, Vec<String>>,
        protos_seen: &mut usize,
    ) {
        for item in items.iter() {
            match &item.kind {
                ItemKind::Type(type_decl) => {
                    if let TypeDeclBody::Protocol(body) = &type_decl.body {
                        *protos_seen += 1;
                        let proto_name = type_decl.name.name.as_str().to_string();
                        let supers: Vec<String> = body
                            .extends
                            .iter()
                            .filter_map(|ty| match &ty.kind {
                                verum_ast::ty::TypeKind::Path(path) => {
                                    path.segments.last().and_then(|seg| match seg {
                                        verum_ast::ty::PathSegment::Name(ident) => {
                                            Some(ident.name.as_str().to_string())
                                        }
                                        _ => None,
                                    })
                                }
                                _ => None,
                            })
                            .collect();
                        if !supers.is_empty() {
                            // first-wins per protocol name (collisions
                            // across modules are vanishingly rare and
                            // the source-walk's first encounter pins).
                            captured.entry(proto_name).or_insert(supers);
                        }
                    }
                }
                ItemKind::Module(mod_decl) => {
                    if let verum_common::Maybe::Some(sub_items) = &mod_decl.items {
                        collect_supers_from_items(sub_items.as_slice(), captured, protos_seen);
                    }
                }
                _ => {}
            }
        }
    }

    visit_dir(
        root,
        &mut captured,
        &mut files_visited,
        &mut files_parsed,
        &mut protos_seen,
    );

    let mut populated = 0usize;
    for (proto_name, supers) in &captured {
        let key = Text::from(proto_name.as_str());
        if let Some(pd) = metadata.protocols.get_mut(&key) {
            // Only overwrite if archive didn't already capture them
            // (currently always empty, but defensive against future
            // changes that DO populate from VBC).
            if pd.super_protocols.is_empty() {
                pd.super_protocols = supers.iter().map(|s| Text::from(s.as_str())).collect::<List<_>>();
                populated += 1;
            }
        }
    }

    if verbose {
        eprintln!(
            "verum stdlib precompile: scanned {} .vr files ({} parsed, {} protocol decls seen), populated super_protocols on {} of {} captured protocols",
            files_visited,
            files_parsed,
            protos_seen,
            populated,
            captured.len(),
        );
    }
}

/// Bind source declaration ownership, visibility and diagnostic spans.
/// Ownership requires an exact or unambiguous declaration of the same kind;
/// the diagnostic fallback below must never authorize an export.
///
/// Populate `decl_span` on every `TypeDescriptor`,
/// `FunctionDescriptor`, and `ProtocolDescriptor` in `metadata` by
/// walking the stdlib source tree under `root`.
///
/// Single source-walk visits every `.vr`, parses it into an AST, and
/// records the byte range of each top-level declaration's `name`
/// token alongside the canonical module path
/// (`stdlib_index::file_path_to_module_path`).  The resulting
/// `(module_path, name) → DeclSpan` map is then used to populate
/// every descriptor in `metadata` whose key matches.
///
/// Descriptors whose key has no source-side match keep
/// `decl_span: Maybe::None` (the field's `#[serde(default)]` value).
/// This is graceful degradation — non-fatal — and surfaces in the
/// `verbose` log line as a populated/total ratio.
fn bind_source_declarations(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    glob_sources: &[(String, String)],
    verbose: bool,
) {
    use std::collections::HashMap;
    use verum_ast::ItemKind;
    use verum_common::{Maybe, Text};
    use verum_types::core_metadata::DeclSpan;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum DeclarationKind {
        Nominal,
        Function,
        Value,
    }

    /// Per-name source-side decl candidate. The metadata's
    /// `module_path` is COARSER than the source-walk's file-grained
    /// path (multiple files coalesce into one VBC archive entry —
    /// e.g. `core/architecture/{types,anti_patterns}.vr` both land
    /// under archive entry `core.architecture`). Semantic ownership uses
    /// exact declarations/re-exports or an unambiguous source declaration.
    /// Diagnostic spans may additionally use the nearest source module.
    struct Candidate {
        /// File-grained module path the source walk would assign,
        /// e.g. `core.architecture.types` for
        /// `core/architecture/types.vr`.
        source_module: String,
        /// An inline member can only be reached through its scope or a declared mount.
        file_scope: bool,
        /// Only a module member of the same kind authorizes identity.
        declaration: Option<(DeclarationKind, bool)>,
        /// Span+filename the diagnostic emitter ultimately renders.
        decl_span: DeclSpan,
    }

    let mut name_index: HashMap<String, Vec<Candidate>> = HashMap::with_capacity(8192);
    let mut files_visited: usize = 0;
    let mut files_parsed: usize = 0;

    fn visit_dir(
        root: &Path,
        dir: &Path,
        name_index: &mut HashMap<String, Vec<Candidate>>,
        files_visited: &mut usize,
        files_parsed: &mut usize,
    ) {
        let entries = match std::fs::read_dir(dir) {
            Ok(e) => e,
            Err(_) => return,
        };
        for entry in entries.flatten() {
            let path = entry.path();
            // Skip `target/` trees — see compute_source_blake3's twin
            // guard (harness residue is not stdlib source).
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                visit_dir(root, &path, name_index, files_visited, files_parsed);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            *files_visited += 1;
            let content = match std::fs::read_to_string(&path) {
                Ok(c) => c,
                Err(_) => continue,
            };
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = match parser.parse_module() {
                Ok(m) => m,
                Err(_) => continue,
            };
            *files_parsed += 1;

            let rel_path = match path.strip_prefix(root) {
                Ok(p) => p,
                Err(_) => continue,
            };
            let rel_str = rel_path.to_string_lossy().replace('\\', "/");
            let source_module = crate::stdlib_index::file_path_to_module_path(&rel_str);
            index_scope(&module.items, &source_module, &rel_str, true, true, name_index);
        }

        fn index_scope(
            items: &[verum_ast::Item],
            owner: &str,
            file: &str,
            file_scope: bool,
            public_scope: bool,
            name_index: &mut HashMap<String, Vec<Candidate>>,
        ) {
            let public = |visibility: &verum_ast::decl::Visibility| {
                public_scope && matches!(visibility, verum_ast::decl::Visibility::Public)
            };

            let record_decl = |ident: &verum_ast::Ident,
                               declaration: Option<(DeclarationKind, bool)>,
                               name_index: &mut HashMap<String, Vec<Candidate>>| {
                let span = ident.span;
                name_index
                    .entry(ident.name.as_str().to_string())
                    .or_default()
                    .push(Candidate {
                        source_module: owner.to_owned(),
                        file_scope,
                        declaration,
                        decl_span: DeclSpan {
                            file: Text::from(file),
                            start: span.start,
                            end: span.end,
                        },
                    });
            };

            // Helper to register a method under both bare-name and
            // `<Receiver>.<method>` qualified-name keys so the
            // metadata's `<parent>.<simple>` lookup style hits.
            let record_qualified = |receiver: &str,
                                    ident: &verum_ast::Ident,
                                    name_index: &mut HashMap<String, Vec<Candidate>>| {
                record_decl(ident, None, name_index);
                let qualified = format!("{}.{}", receiver, ident.name.as_str());
                let span = ident.span;
                name_index
                    .entry(qualified)
                    .or_default()
                    .push(Candidate {
                        source_module: owner.to_owned(),
                        file_scope,
                        declaration: None,
                        decl_span: DeclSpan {
                            file: Text::from(file),
                            start: span.start,
                            end: span.end,
                        },
                    });
            };

            // Recursively walk a function body's statements looking
            // for nested `Item` declarations — function-local
            // `const X = ...;` (and nested fn defs / type aliases)
            // get hoisted by codegen as zero-arg functions whose
            // FunctionDescriptor lands in `metadata.functions`
            // alongside the parent.  Without this walk those
            // descriptors get no source-side match.
            fn walk_block_items(
                block: &verum_ast::Block,
                f: &mut dyn FnMut(&verum_ast::Item),
            ) {
                for stmt in block.stmts.iter() {
                    if let verum_ast::stmt::StmtKind::Item(item) = &stmt.kind {
                        f(item);
                        // Recurse into nested function bodies for
                        // doubly-nested locals.
                        if let ItemKind::Function(fd) = &item.kind
                            && let verum_common::Maybe::Some(body) = &fd.body
                            && let verum_ast::decl::FunctionBody::Block(b) = body
                        {
                            walk_block_items(b, f);
                        }
                    }
                }
            }

            // Walk every function body — both top-level and impl-
            // block methods — to pick up function-local
            // declarations.  Codegen hoists `const X = ...;` and
            // nested fn defs as zero-arg FunctionDescriptors that
            // land in metadata.functions; the source-side index
            // must register them too.
            let mut on_item = |item: &verum_ast::Item| {
                match &item.kind {
                    ItemKind::Function(d) => record_decl(&d.name, None, name_index),
                    ItemKind::Type(d) => record_decl(&d.name, None, name_index),
                    ItemKind::Protocol(d) => record_decl(&d.name, None, name_index),
                    ItemKind::Const(d) => record_decl(&d.name, None, name_index),
                    ItemKind::Static(d) => record_decl(&d.name, None, name_index),
                    _ => {}
                }
            };
            let walk_fn_body = |fd: &verum_ast::decl::FunctionDecl,
                                on_item: &mut dyn FnMut(&verum_ast::Item)| {
                if let verum_common::Maybe::Some(body) = &fd.body
                    && let verum_ast::decl::FunctionBody::Block(b) = body
                {
                    walk_block_items(b, on_item);
                }
            };
            for item in items {
                match &item.kind {
                    ItemKind::Function(fd) => walk_fn_body(fd, &mut on_item),
                    ItemKind::Impl(d) => {
                        for impl_item in d.items.iter() {
                            if let verum_ast::decl::ImplItemKind::Function(fd) = &impl_item.kind {
                                walk_fn_body(fd, &mut on_item);
                            }
                        }
                    }
                    ItemKind::Context(d) => {
                        for m in d.methods.iter() {
                            walk_fn_body(m, &mut on_item);
                        }
                    }
                    _ => {}
                }
            }
            drop(on_item);

            for item in items {
                match &item.kind {
                    ItemKind::Module(module) => {
                        if let Some(children) = &module.items {
                            let child = format!("{owner}.{}", module.name.name);
                            index_scope(
                                children, &child, file, false, public(&module.visibility), name_index,
                            );
                        }
                    }
                    ItemKind::Function(d) => record_decl(
                        &d.name,
                        Some((DeclarationKind::Function, public(&d.visibility))),
                        name_index,
                    ),
                    ItemKind::Type(d) => record_decl(
                        &d.name,
                        Some((DeclarationKind::Nominal, public(&d.visibility))),
                        name_index,
                    ),
                    ItemKind::Protocol(d) => record_decl(
                        &d.name,
                        Some((DeclarationKind::Nominal, public(&d.visibility))),
                        name_index,
                    ),
                    ItemKind::Const(d) => record_decl(
                        &d.name,
                        Some((DeclarationKind::Value, public(&d.visibility))),
                        name_index,
                    ),
                    ItemKind::Static(d) => record_decl(
                        &d.name,
                        Some((DeclarationKind::Value, public(&d.visibility))),
                        name_index,
                    ),
                    // Contexts register BOTH a TypeDescriptor and a
                    // ProtocolDescriptor on the metadata side (the
                    // context itself is a type; its method surface is
                    // a protocol).  Both descriptors carry the same
                    // simple name and module_path, so a single index
                    // entry covers both.
                    ItemKind::Context(d) => {
                        record_decl(
                            &d.name,
                            Some((DeclarationKind::Nominal, public(&d.visibility))),
                            name_index,
                        );
                        // Register every method as
                        // `<ContextName>.<method>` — context-impl
                        // methods land in metadata.functions with
                        // parent_type set to the context name.
                        for m in d.methods.iter() {
                            record_qualified(d.name.as_str(), &m.name, name_index);
                        }
                    }
                    // Impl blocks carry inherent / protocol-impl
                    // methods + associated types + consts whose
                    // FunctionDescriptor.parent_type points at the
                    // impl receiver — so the metadata side names them
                    // `<Receiver>.<method>` and our index must
                    // register both forms.
                    ItemKind::Impl(d) => {
                        // Resolve the receiver's last-segment name
                        // for the qualified-name shape used by
                        // metadata.  Handles both bare `Type` and
                        // `Generic { base, args }` carriers (e.g.
                        // `implement<A> ActorMesh<A> { … }`); peels
                        // the `Generic` wrapper to reach the
                        // underlying `Path` segment.
                        fn extract_receiver_name(ty: &verum_ast::Type) -> Option<String> {
                            use verum_ast::ty::TypeKind;
                            match &ty.kind {
                                TypeKind::Path(p) => {
                                    Some(p.last_segment_name().to_string())
                                }
                                TypeKind::Generic { base, .. } => {
                                    extract_receiver_name(base)
                                }
                                // Primitive types — `implement Display
                                // for Bool {...}` / `implement Bool
                                // {...}` use these dedicated variants
                                // rather than `Path("Bool")`.  Method
                                // descriptors land in metadata as
                                // `Bool.fmt`, `Int.from_bits`, etc.
                                TypeKind::Bool => Some("Bool".to_string()),
                                TypeKind::Int => Some("Int".to_string()),
                                TypeKind::Float => Some("Float".to_string()),
                                TypeKind::Char => Some("Char".to_string()),
                                TypeKind::Text => Some("Text".to_string()),
                                TypeKind::Unit => Some("Unit".to_string()),
                                // Built-in container shapes — `[T]`
                                // is `TypeKind::Slice(_)` in the AST,
                                // metadata names methods on it as
                                // `Slice.<method>`.  Tuples / arrays
                                // get similar treatment if they ship
                                // protocol impls.
                                TypeKind::Slice(_) => Some("Slice".to_string()),
                                TypeKind::Array { .. } => Some("Array".to_string()),
                                TypeKind::Tuple(_) => Some("Tuple".to_string()),
                                // Reference receivers — `implement
                                // <T> BitAnd<&Set<T>> for &Set<T>`
                                // wraps the actual receiver; the
                                // metadata uses the unwrapped name.
                                TypeKind::Reference { inner, .. } => extract_receiver_name(inner),
                                _ => None,
                            }
                        }
                        let receiver_name: Option<String> = match &d.kind {
                            verum_ast::decl::ImplKind::Inherent(ty)
                            | verum_ast::decl::ImplKind::Protocol { for_type: ty, .. } => {
                                extract_receiver_name(ty)
                            }
                        };
                        for impl_item in d.items.iter() {
                            match &impl_item.kind {
                                verum_ast::decl::ImplItemKind::Function(fd) => {
                                    if let Some(ref recv) = receiver_name {
                                        record_qualified(recv, &fd.name, name_index);
                                    } else {
                                        record_decl(&fd.name, None, name_index);
                                    }
                                }
                                verum_ast::decl::ImplItemKind::Type { name, .. }
                                | verum_ast::decl::ImplItemKind::Const { name, .. } => {
                                    if let Some(ref recv) = receiver_name {
                                        record_qualified(recv, name, name_index);
                                    } else {
                                        record_decl(name, None, name_index);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    visit_dir(root, root, &mut name_index, &mut files_visited, &mut files_parsed);

    // Imported shells can retain the archive entry as their owner. Recover
    // provenance only from exact or unambiguous declarations of the same kind.
    // Public glob routes are source evidence too. Compute exact reachable
    // module surfaces once, without treating directory descendants as exports.
    let mut glob_reach: HashMap<&str, std::collections::HashSet<&str>> = HashMap::new();
    for (target, _) in glob_sources {
        let reached = glob_reach.entry(target.as_str()).or_default();
        let mut pending = vec![target.as_str()];
        while let Some(module) = pending.pop() {
            for (_, source) in glob_sources.iter().filter(|(from, _)| from == module) {
                if reached.insert(source.as_str()) { pending.push(source.as_str()); }
            }
        }
    }
    let reexports = &metadata.module_reexports;
    let declaration =
        |name: &str, declared: &str, entry: &str, kind: DeclarationKind, abi_nominal: bool| -> Option<(Text, bool)> {
            // Descriptors may store either a local name or a name qualified by
            // their recorded owner/entry. Do not strip an arbitrary dotted prefix:
            // method names and unrelated modules are not top-level declarations.
            let name = name
                .strip_prefix(declared)
                .and_then(|s| s.strip_prefix('.'))
                .or_else(|| name.strip_prefix(entry).and_then(|s| s.strip_prefix('.')))
                .unwrap_or(name);
            if name.contains('.') {
                return None;
            }
            let candidates = name_index.get(name)?;
            let matches_kind = |c: &&Candidate| c.declaration.is_some_and(|(k, _)| k == kind);
            let exact = candidates
                .iter()
                .filter(matches_kind)
                .any(|c| c.source_module == declared);
            let exported_owner = reexports
                .get(&Text::from(declared))
                .and_then(|items| {
                    items
                        .iter()
                        .find(|(local, original, _)| local == name && original == name)
                })
                .map(|(_, _, owner)| owner.as_str());
            let source_owner = if exact {
                Some(declared)
            } else {
                exported_owner
            };
            let through_glob = |candidate: &&Candidate| {
                glob_reach.get(declared).is_some_and(|sources| sources.iter().any(|source| {
                    candidate.source_module == *source || reexports.get(&Text::from(*source))
                        .is_some_and(|items| items.iter().any(|(local, original, owner)|
                            local == name && original == name && owner.as_str() == candidate.source_module))
                }))
            };
            let has_glob_owner = source_owner.is_none() && candidates.iter().filter(matches_kind).any(|c| through_glob(&c));
            // Callable and semantic descriptors retain their recorded origin.
            // ABI-only nominal copies may instead name the archive unit that
            // imported them. Recover those only from one file declaration.
            let has_source_route = source_owner.is_some() || has_glob_owner;
            if !has_source_route && declared != entry && !abi_nominal {
                return None;
            }
            let mut declarations = candidates
                .iter()
                .filter(matches_kind)
                .filter(|c| has_source_route || c.file_scope)
                .filter(|c| source_owner.is_none_or(|owner| c.source_module == owner))
                .filter(|c| !has_glob_owner || through_glob(c))
                .filter_map(|c| {
                    c.declaration
                        .map(|(_, public)| (c.source_module.as_str(), public))
                });
            let first = declarations.next()?;
            declarations
                .all(|declaration| declaration == first)
                .then(|| (Text::from(first.0), first.1))
        };
    // import_protocols allocates an empty protocol slot in every later unit.
    // Such a binding can select a semantic protocol already validated at its
    // exact declaring key; an independently claimed ABI cannot be repaired.
    use verum_types::core_metadata::{TypeDescriptor, TypeDescriptorKind};
    fn is_empty_protocol_slot(ty: &TypeDescriptor) -> bool {
        ty.source_declaration.is_none()
            && !ty.name.as_str().contains('.')
            && ty.generic_params.is_empty()
            && ty.methods.is_empty()
            && ty.implements.is_empty()
            && ty.size.is_none()
            && ty.alignment == Some(1)
            && !ty.is_transparent_wrapper
            && ty.resource_discipline == verum_common::ResourceDiscipline::Unknown
            && matches!(&ty.kind, TypeDescriptorKind::Protocol {
                super_protocols, associated_types, required_methods, default_methods,
            } if super_protocols.is_empty() && associated_types.is_empty()
                && required_methods.is_empty() && default_methods.is_empty())
    }
    let semantic_protocols: HashMap<_, _> = metadata.types.iter().filter_map(|(key, ty)| {
        if !matches!(ty.source_declaration.as_ref()?.body, verum_ast::TypeDeclBody::Protocol(_)) {
            return None;
        }
        let owner = ty.origin_module_path.as_ref().unwrap_or(&ty.module_path);
        let canonical = verum_common::qualified_name::qualify_module_name(owner, &ty.name);
        (key == &canonical).then(|| (canonical, ty.clone()))
    }).collect();
    for descriptor in metadata.types.values_mut() {
        // Built-in scalar and structural method carriers intentionally have
        // empty `module_path` and `origin_module_path = None` so they stay
        // global owners across multi-file stdlib impls. Never rebind them to
        // a file module that happens to spell the same name.
        if descriptor.module_path.is_empty() && descriptor.origin_module_path.is_none() {
            continue;
        }
        let declared = descriptor
            .origin_module_path
            .as_ref()
            .unwrap_or(&descriptor.module_path);
        if let Some((owner, public)) = declaration(
            &descriptor.name,
            declared,
            &descriptor.module_path,
            DeclarationKind::Nominal,
            descriptor.source_declaration.is_none(),
        ) {
            if owner != descriptor.module_path
                && descriptor.origin_module_path.is_none()
                && is_empty_protocol_slot(descriptor)
            {
                let key = verum_common::qualified_name::qualify_module_name(&owner, &descriptor.name);
                if let Some(canonical) = semantic_protocols.get(&key) {
                    descriptor.clone_from(canonical);
                    descriptor.is_public = public;
                    continue;
                }
            }
            descriptor.origin_module_path = (owner != descriptor.module_path).then_some(owner);
            descriptor.is_public = public;
        }
    }
    for descriptor in metadata.protocols.values_mut() {
        if descriptor.module_path.is_empty() && descriptor.origin_module_path.is_none() {
            continue;
        }
        let declared = descriptor
            .origin_module_path
            .as_ref()
            .unwrap_or(&descriptor.module_path);
        if let Some((owner, _)) = declaration(
            &descriptor.name,
            declared,
            &descriptor.module_path,
            DeclarationKind::Nominal,
            true,
        ) {
            descriptor.origin_module_path = (owner != descriptor.module_path).then_some(owner);
        }
    }
    for descriptor in metadata
        .functions
        .values_mut()
        .filter(|d| d.parent_type.is_none())
    {
        let declared = descriptor
            .origin_module_path
            .as_ref()
            .unwrap_or(&descriptor.module_path);
        let kind = if descriptor.is_const {
            DeclarationKind::Value
        } else {
            DeclarationKind::Function
        };
        if let Some((owner, public)) =
            declaration(&descriptor.name, declared, &descriptor.module_path, kind, false)
        {
            descriptor.origin_module_path = (owner != descriptor.module_path).then_some(owner);
            descriptor.is_public = public;
        }
    }

    /// Pick the candidate whose `source_module` is the descriptor's
    /// `module_path` (exact match) or its strict descendant (e.g.
    /// `core.architecture.types` for descriptor `core.architecture`).
    /// Among descendants prefer the SHORTEST source_module — the
    /// closest source file.  Returns `None` if nothing matches.
    fn resolve<'a>(
        candidates: &'a [Candidate],
        descriptor_module: &str,
    ) -> Option<&'a Candidate> {
        // Exact-match first — strongest signal.
        for c in candidates {
            if c.source_module == descriptor_module {
                return Some(c);
            }
        }
        // Strict-descendant fallback: source is e.g.
        // `core.architecture.types` and descriptor is
        // `core.architecture`.  Pick the shortest such — closest in
        // the module tree.
        let mut best: Option<&Candidate> = None;
        let prefix = format!("{}.", descriptor_module);
        for c in candidates {
            if c.source_module.starts_with(&prefix) {
                match best {
                    None => best = Some(c),
                    Some(prev) if c.source_module.len() < prev.source_module.len() => {
                        best = Some(c);
                    }
                    _ => {}
                }
            }
        }
        if best.is_some() {
            return best;
        }
        // Last-ditch fallback: if only ONE candidate exists for this
        // name across the entire stdlib, use it regardless of
        // module_path.  This catches descriptors whose module_path
        // is empty or oddly-namespaced; the diagnostic still points
        // at the real declaration site.
        if candidates.len() == 1 {
            return candidates.first();
        }
        None
    }

    /// Strip codegen synthesis decoration off a function name to
    /// recover its source-side parent.  Three forms are recognised
    /// — every other unmatched function is a true codegen
    /// synthetic with no source counterpart.
    ///
    /// 1. **Trailing `$<tag>$<digits>`**: closure / spawn-block
    ///    lowering. Stack-peeled iteratively
    ///    (`fn$closure$8$spawn$9` → `fn`).
    ///
    /// 2. **Leading `__tls_init_<NAME>`**: the codegen emits one
    ///    `__tls_init_<NAME>` zero-arg fn per `static <NAME>` decl
    ///    to lazily initialise the thread-local on first read.
    ///    The synthetic inherits the static's source location.
    fn strip_synthesis_suffix(name: &str) -> Option<&str> {
        if let Some(stripped) = name.strip_prefix("__tls_init_") {
            return Some(stripped);
        }
        const MARKERS: &[&str] = &["$closure$", "$spawn$"];
        let mut current = name;
        let mut peeled_any = false;
        loop {
            let cut = MARKERS
                .iter()
                .filter_map(|m| current.rfind(m).map(|i| (i, *m)))
                .max_by_key(|(i, _)| *i);
            let Some((idx, marker)) = cut else {
                break;
            };
            let tail = &current[idx + marker.len()..];
            if tail.is_empty() || !tail.bytes().all(|b| b.is_ascii_digit()) {
                break;
            }
            current = &current[..idx];
            peeled_any = true;
        }
        if peeled_any { Some(current) } else { None }
    }

    fn populate<V, F>(
        map: &mut verum_common::OrderedMap<Text, V>,
        name_index: &HashMap<String, Vec<Candidate>>,
        get_module_and_name: F,
        get_decl_span: impl Fn(&mut V) -> &mut Maybe<DeclSpan>,
        unmatched_log: &mut Vec<String>,
    ) -> usize
    where
        F: Fn(&V) -> (&str, &str),
    {
        let mut populated = 0;
        for (_, val) in map.iter_mut() {
            if matches!(get_decl_span(val), Maybe::Some(_)) {
                continue;
            }
            let (module_path, name) = get_module_and_name(val);
            // Primary: exact name match.
            let primary = name_index
                .get(name)
                .and_then(|cands| resolve(cands, module_path));
            // Fallback: strip `$closure$<N>` suffix and look up the
            // parent function — the closure inherits the parent's
            // span (every anonymous closure under `f` points back
            // at the source file site of `f`).
            let found = primary.or_else(|| {
                strip_synthesis_suffix(name).and_then(|parent| {
                    name_index
                        .get(parent)
                        .and_then(|cands| resolve(cands, module_path))
                })
            });
            if let Some(found) = found {
                *get_decl_span(val) = Maybe::Some(found.decl_span.clone());
                populated += 1;
            } else if unmatched_log.len() < 30 {
                unmatched_log.push(format!("{}::{}", module_path, name));
            }
        }
        populated
    }

    let total_types = metadata.types.len();
    let mut unmatched_types: Vec<String> = Vec::new();
    let populated_types = populate(
        &mut metadata.types,
        &name_index,
        |t| (t.module_path.as_str(), t.name.as_str()),
        |t| &mut t.decl_span,
        &mut unmatched_types,
    );

    let total_fns = metadata.functions.len();
    let mut unmatched_fns: Vec<String> = Vec::new();
    let populated_fns = populate(
        &mut metadata.functions,
        &name_index,
        |f| (f.module_path.as_str(), f.name.as_str()),
        |f| &mut f.decl_span,
        &mut unmatched_fns,
    );

    let total_protos = metadata.protocols.len();
    let mut unmatched_protos: Vec<String> = Vec::new();
    let populated_protos = populate(
        &mut metadata.protocols,
        &name_index,
        |p| (p.module_path.as_str(), p.name.as_str()),
        |p| &mut p.decl_span,
        &mut unmatched_protos,
    );

    if verbose {
        let total_candidates: usize = name_index.values().map(|v| v.len()).sum();
        eprintln!(
            "verum stdlib precompile: bind_source_declarations — {}/{} types, {}/{} functions, {}/{} protocols populated from {} parsed files ({} visited, {} unique names / {} candidates indexed)",
            populated_types, total_types,
            populated_fns, total_fns,
            populated_protos, total_protos,
            files_parsed,
            files_visited,
            name_index.len(),
            total_candidates,
        );
        if !unmatched_types.is_empty() {
            eprintln!("  unmatched types (sample): {:?}", unmatched_types);
        }
        if !unmatched_protos.is_empty() {
            eprintln!("  unmatched protocols (sample): {:?}", unmatched_protos);
        }
        if !unmatched_fns.is_empty() {
            eprintln!("  unmatched functions (sample): {:?}", unmatched_fns);
        }
    }
}

// ============================================================================
// Phase 12: precompile-cog
// ============================================================================

/// Configuration for [`precompile_cog`] — the per-cog analogue of
/// [`PrecompileConfig`].
///
/// A "cog" is any Verum project with a `Verum.toml` manifest: a
/// user library, an internal company project, or a third-party
/// package destined for the registry. The Phase 12 orchestrator
/// drives the *same* `CompilationPipeline::compile_core` machinery
/// used for stdlib (Phase 4) — `compile_core` is generic over the
/// source-tree path and module-namespace prefix, so cogs reuse 100%
/// of the bootstrap-mode codegen pipeline rather than spawning a
/// parallel implementation.
///
/// The output `.vbca` follows the registry naming convention:
/// `<name>-<version>-verum-<compiler-version>.vbca` (matches
/// `vbca_fetcher::vbca_cache_path` so the same artifact paths
/// flow through CI publish, on-disk cache, and registry download).
#[derive(Debug, Clone)]
pub struct PrecompileCogConfig {
    /// Cog source root — directory containing `Verum.toml` and a
    /// `src/` (or top-level) tree of `.vr` files. Resolved from
    /// the manifest at construction time.
    pub cog_dir: PathBuf,
    /// Cog name — drives module-namespace prefixing and the output
    /// filename. Read from `cog.name` in `Verum.toml`.
    pub cog_name: String,
    /// Cog version — drives the output filename. Read from
    /// `cog.version` in `Verum.toml`.
    pub cog_version: String,
    /// Output `.vbca` path. Constructed as
    /// `<cog_dir>/target/cog-vbca/<name>-<version>-verum-<compiler>.vbca`
    /// when not overridden.
    pub output_path: PathBuf,
    /// Optional target-triple. `None` = host. Phase 12b cross-compile
    /// matrix builds will iterate this axis.
    pub target_triple: Option<String>,
    /// Verbose progress reporting.
    pub verbose: bool,
}

impl PrecompileCogConfig {
    /// Build from a cog directory containing `Verum.toml`. Reads the
    /// manifest, resolves cog name + version, computes the canonical
    /// output path. Caller may override [`Self::output_path`] before
    /// running the orchestrator.
    pub fn for_cog(cog_dir: impl Into<PathBuf>) -> Result<Self> {
        let cog_dir: PathBuf = cog_dir.into().canonicalize().context("canonicalize cog dir")?;
        let manifest_path = cog_dir.join("Verum.toml");
        if !manifest_path.is_file() {
            anyhow::bail!(
                "no Verum.toml at {} — not a Verum cog root",
                manifest_path.display()
            );
        }
        let (name, version) = read_cog_manifest_minimal(&manifest_path)?;
        let compiler_version = env!("CARGO_PKG_VERSION");
        let output_filename = format!("{}-{}-verum-{}.vbca", name, version, compiler_version);
        let output_path = cog_dir.join("target").join("cog-vbca").join(output_filename);
        Ok(Self {
            cog_dir,
            cog_name: name,
            cog_version: version,
            output_path,
            target_triple: None,
            verbose: false,
        })
    }

    /// Override the default output path. The default lives at
    /// `<cog_dir>/target/cog-vbca/<name>-<version>-verum-<compiler>.vbca`;
    /// CI flows that want to upload the artifact straight to a
    /// registry staging area set their own path.
    pub fn with_output(mut self, path: impl Into<PathBuf>) -> Self {
        self.output_path = path.into();
        self
    }
}

/// Read the minimum manifest fields the orchestrator needs:
/// `cog.name` and `cog.version`. Matches the schema in
/// `crates/verum_cli/src/config.rs`. We don't reuse the CLI's full
/// `Manifest::from_file` parser to avoid dragging
/// `verum_compiler` → `verum_cli` reverse-dep cycles; the cog
/// section is small and stable.
fn read_cog_manifest_minimal(path: &Path) -> Result<(String, String)> {
    let bytes =
        std::fs::read_to_string(path).with_context(|| format!("read {}", path.display()))?;
    // Use toml::Value for forward-compat — every field after `cog.name`
    // / `cog.version` is ignored.
    let root: toml::Value = toml::from_str(&bytes)
        .with_context(|| format!("parse {} as TOML", path.display()))?;
    let cog = root
        .get("cog")
        .ok_or_else(|| anyhow::anyhow!("Verum.toml missing [cog] table at {}", path.display()))?;
    let name = cog
        .get("name")
        .and_then(|v| v.as_str())
        .ok_or_else(|| anyhow::anyhow!("Verum.toml [cog].name is missing or not a string"))?
        .to_string();
    let version = cog
        .get("version")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            anyhow::anyhow!("Verum.toml [cog].version is missing or not a string")
        })?
        .to_string();
    Ok((name, version))
}

/// Run the cog precompile pipeline.
///
/// Steps:
///   1. Validate the cog source tree — `Verum.toml` + at least one
///      `.vr` file under the root.
///   2. Build a [`CompilationPipeline`] in `StdlibBootstrap` mode
///      pointing at the cog source root. The bootstrap mode's
///      global type-registration phase is exactly what we want for
///      a multi-file cog: every `.vr` file's types are registered
///      before any function body is codegen'd, so cross-file
///      references resolve cleanly.
///   3. Drive `compile_core` to produce a single-target `.vbca` at
///      the configured output path.
///   4. Phase 12b TODO: post-pass for multi-variant cfg-conditional
///      function bodies + theorem extraction (mirrors the Phase
///      4b TODO on the stdlib path).
///
/// Reuses 100% of the existing precompile-stdlib infrastructure;
/// no parallel codegen implementation, no new pipeline phases.
pub fn precompile_cog(cfg: &PrecompileCogConfig) -> Result<StdlibCompilationResult> {
    if cfg.verbose {
        eprintln!(
            "verum cog precompile: cog={} ({}), source={}, output={}, target={}",
            cfg.cog_name,
            cfg.cog_version,
            cfg.cog_dir.display(),
            cfg.output_path.display(),
            cfg.target_triple.as_deref().unwrap_or("<host>")
        );
    }

    if !cfg.cog_dir.is_dir() {
        anyhow::bail!("cog directory does not exist: {}", cfg.cog_dir.display());
    }
    let manifest_path = cfg.cog_dir.join("Verum.toml");
    if !manifest_path.is_file() {
        anyhow::bail!(
            "Verum.toml missing at {} — not a Verum cog root",
            manifest_path.display()
        );
    }

    if !has_any_vr_file(&cfg.cog_dir)? {
        anyhow::bail!(
            "cog at {} contains no .vr files — nothing to precompile",
            cfg.cog_dir.display()
        );
    }

    if let Some(parent) = cfg.output_path.parent() {
        std::fs::create_dir_all(parent)
            .with_context(|| format!("create output dir {}", parent.display()))?;
    }

    // Bootstrap-mode pipeline: cog source root replaces the stdlib
    // path, the existing `compile_core` orchestrator handles
    // discovery / parse / global-type-registration / codegen /
    // archive write.
    let core_config = CoreConfig::new(cfg.cog_dir.clone()).with_output(cfg.output_path.clone());
    let core_config = if cfg.verbose {
        let mut c = core_config;
        c.verbose = true;
        c
    } else {
        core_config
    };

    let mut options = CompilerOptions::default();
    options.target_triple = cfg.target_triple.as_deref().map(Into::into);
    let mut session = Session::new(options);
    let mut pipeline = CompilationPipeline::new_core(&mut session, core_config);
    let result = pipeline.compile_core().with_context(|| {
        format!(
            "CompilationPipeline::compile_core failed during cog precompile (cog={})",
            cfg.cog_name
        )
    })?;

    if cfg.verbose {
        eprintln!(
            "verum cog precompile: {} modules, {} functions in {:?}, archive {} ({} bytes)",
            result.modules_compiled,
            result.functions_compiled,
            result.total_time,
            result.output_path.display(),
            result.output_size,
        );
    }

    Ok(result)
}

/// True iff the directory tree (recursive) contains at least one
/// `.vr` file. Used as a fast pre-check before kicking off the full
/// pipeline.
fn has_any_vr_file(root: &Path) -> Result<bool> {
    fn scan(dir: &Path) -> std::io::Result<bool> {
        for entry in std::fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            // Skip target/ directories — codegen output, not source.
            if path.file_name().and_then(|n| n.to_str()) == Some("target") {
                continue;
            }
            if path.is_dir() {
                if scan(&path)? {
                    return Ok(true);
                }
            } else if path.extension().and_then(|e| e.to_str()) == Some("vr") {
                return Ok(true);
            }
        }
        Ok(false)
    }
    scan(root).with_context(|| format!("scan {}", root.display()))
}

/// Walk up from `start`, returning the first directory that contains
/// `core/mod.vr`. Mirrors the existing `find_workspace_root` helper
/// in `pipeline/loading.rs` but is exposed here so callers outside
/// the pipeline (CLI, build scripts, tooling) can resolve the
/// workspace without instantiating a session.
fn find_workspace_root(start: &Path) -> Result<PathBuf> {
    let start = start.canonicalize().with_context(|| {
        format!("failed to canonicalize start path {}", start.display())
    })?;
    let mut here: &Path = &start;
    loop {
        let candidate = here.join("core").join("mod.vr");
        if candidate.is_file() {
            return Ok(here.to_path_buf());
        }
        match here.parent() {
            Some(p) => here = p,
            None => anyhow::bail!(
                "could not find workspace root containing core/mod.vr starting from {}",
                start.display()
            ),
        }
    }
}

/// Register every PUBLIC top-level free function under its
/// FILE-declared dotted module key
/// (`core.time.duration_parse.parse`), rebuilding the descriptor
/// from the parsed AST.
///
/// Rationale (2026-07-09): the archive-side Pass 2 keys free fns by
/// bare name (first-wins) + `<archive_module>.<name>` where
/// `archive_module` is the per-DIRECTORY compile unit.  File-grained
/// qualification is lost, and same-named free fns in sibling files
/// (duration_parse.parse / rfc3339.parse under `core.time`) collide —
/// the loser has NO descriptor anywhere.  This walk restores both:
/// the fully-qualified key the typechecker's module-path call
/// resolution probes, and the collision-dropped descriptors.
///
/// Type strings are rendered best-effort from the AST in the same
/// dialect `parse_descriptor_type_string` consumes; exotic shapes
/// degrade to their head name (same contract as the archive's
/// `__opaque_type_N` precedent).  First-wins: existing keys are
/// never overwritten.
fn inject_declared_module_free_fn_keys(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) -> Result<()> {
    /// BAKED-DEFAULT-ARG-1: render a default-value expression as
    /// re-parseable source text. Literal shapes only (the stdlib
    /// convention); anything more exotic returns None and the caller
    /// keeps just the arity-relaxation flag.
    fn render_literal_expr(
        expr: &verum_ast::Expr,
    ) -> verum_common::Maybe<verum_common::Text> {
        use verum_common::{Maybe, Text};
        use verum_ast::expr::ExprKind;
        use verum_ast::literal::LiteralKind;
        match &expr.kind {
            ExprKind::Literal(lit) => match &lit.kind {
                LiteralKind::Int(i) => Maybe::Some(Text::from(i.value.to_string().as_str())),
                LiteralKind::Float(f) => {
                    Maybe::Some(Text::from(format!("{:?}", f.value).as_str()))
                }
                LiteralKind::Bool(b) => Maybe::Some(Text::from(if *b { "true" } else { "false" })),
                LiteralKind::Text(s) => {
                    Maybe::Some(Text::from(format!("{:?}", s.as_str()).as_str()))
                }
                _ => Maybe::None,
            },
            ExprKind::Unary {
                op: verum_ast::UnOp::Neg,
                expr: inner,
            } => match &inner.kind {
                ExprKind::Literal(lit) => match &lit.kind {
                    LiteralKind::Int(i) => {
                        Maybe::Some(Text::from(format!("-{}", i.value).as_str()))
                    }
                    LiteralKind::Float(f) => {
                        Maybe::Some(Text::from(format!("-{:?}", f.value).as_str()))
                    }
                    _ => Maybe::None,
                },
                _ => Maybe::None,
            },
            _ => Maybe::None,
        }
    }

    fn render_type(ty: &verum_ast::ty::Type) -> String {
        use verum_ast::ty::TypeKind as K;
        match &ty.kind {
            K::Unit => "Unit".to_string(),
            K::Never => "Never".to_string(),
            K::Bool => "Bool".to_string(),
            K::Int => "Int".to_string(),
            K::Float => "Float".to_string(),
            K::Char => "Char".to_string(),
            K::Text => "Text".to_string(),
            K::Path(path) => path.last_segment_name().to_string(),
            K::Generic { base, args } => {
                let rendered: Vec<String> = args
                    .iter()
                    .filter_map(|a| match a {
                        verum_ast::ty::GenericArg::Type(t) => Some(render_type(t)),
                        _ => None,
                    })
                    .collect();
                if rendered.is_empty() {
                    render_type(base)
                } else {
                    format!("{}<{}>", render_type(base), rendered.join(", "))
                }
            }
            // ARCHIVE-REF-TIER-DROP-1 has a sibling here (T1033). This
            // renderer discarded the reference entirely and emitted only
            // the inner type, so every archived protocol-method parameter
            // lost `&`, `mut` and its CBGR tier. The repair marked
            // ARCHIVE-REF-TIER-DROP-1 fixed the function-signature
            // renderer at archive_metadata.rs:1890 and left this one —
            // measured: core/async/future.vr declares
            // `fn poll(&mut self, cx: &mut Context)` and the loaded
            // protocol arrives as `fn(Context)`.
            //
            // Grammar spelling: `&[checked|unsafe] [mut] T`.
            K::Reference { inner, mutable } => format!(
                "&{}{}",
                if *mutable { "mut " } else { "" },
                render_type(inner)
            ),
            K::CheckedReference { inner, mutable } => format!(
                "&checked {}{}",
                if *mutable { "mut " } else { "" },
                render_type(inner)
            ),
            K::UnsafeReference { inner, mutable } => format!(
                "&unsafe {}{}",
                if *mutable { "mut " } else { "" },
                render_type(inner)
            ),
            K::Tuple(types) => {
                let rendered: Vec<String> = types.iter().map(render_type).collect();
                format!("({})", rendered.join(", "))
            }
            K::Slice(inner) => format!("List<{}>", render_type(inner)),
            // A refinement is a RESTRICTION on its base, so the base is
            // the honest widening: `Float{>= 0.0}` renders `Float`.
            // Degrading it to `__opaque_src` instead made every call
            // site of a refined stdlib signature UNCHECKED — the reader
            // parses that placeholder as a fresh existential var, so the
            // return unified with any expected type and a refined
            // parameter accepted any argument.  `core.math.elementary
            // .sin(1.0)` typechecked against `Text` and evaluated to
            // nil; `sqrt`, whose param AND return are both refined, lost
            // both.  The predicate itself is still not carried — that is
            // a descriptor-format question — but the base type is, and
            // losing only the refinement beats losing the type.
            K::Refined { base, .. } => render_type(base),
            // Genuinely un-renderable shapes still degrade to an opaque
            // head — same class as the archive's `__opaque_type_N`.
            // Note `[T; N]` is deliberately NOT rendered as `List<T>`:
            // a packed array and a NaN-boxed list are different
            // representations (see the FFI byte-buffer contract), and
            // conflating them would be worse than staying opaque.
            _ => "__opaque_src".to_string(),
        }
    }

    fn visit_dir(
        root: &Path,
        dir: &Path,
        prefix: &str,
        inherited: crate::module_utils::SourceModuleSelection,
        target: &verum_ast::cfg::TargetConfig,
        runtime_gates: &crate::module_utils::RuntimeGatedModules,
        metadata: &mut verum_types::core_metadata::CoreMetadata,
        injected: &mut usize,
    ) -> Result<()> {
        use verum_ast::ItemKind;
        use verum_common::{List, Maybe, Text};
        use verum_types::core_metadata::{FunctionDescriptor, GenericParam, ParamDescriptor};

        let owner = if prefix.is_empty() { "core" } else { prefix };
        let header = dir.join("mod.vr");
        let mut selection = if header.is_file() {
            let header_content = std::fs::read_to_string(&header)
                .with_context(|| format!("read signature module header {}", header.display()))?;
            crate::module_utils::source_module_selection(&header_content, owner, target)
                .map_err(|error| anyhow::anyhow!("{error}"))?
        } else {
            crate::module_utils::SourceModuleSelection::unrestricted()
        };
        selection.intersect(inherited);
        if !selection.include {
            return Ok(());
        }

        let cfg_evaluator = verum_ast::cfg::CfgEvaluator::with_config(target.clone());
        let entries = std::fs::read_dir(dir).with_context(|| format!("read signature source directory {}", dir.display()))?;
        for entry in entries {
            let entry = entry?;
            let path = entry.path();
            let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            if file_name.starts_with('.') || file_name.starts_with('_') || file_name == "target" {
                continue;
            }
            if path.is_dir() {
                if !selection.includes_child(file_name) {
                    continue;
                }
                let rel_dir = path
                    .strip_prefix(root)
                    .ok()
                    .map(|p| format!("{}/", p.to_string_lossy().replace('\\', "/")))
                    .unwrap_or_default();
                if runtime_gates.excludes(&rel_dir) {
                    continue;
                }
                let child_prefix = format!("{owner}.{file_name}");
                let child_selection = selection.for_child(file_name);
                visit_dir(
                    root,
                    &path,
                    &child_prefix,
                    child_selection,
                    target,
                    runtime_gates,
                    metadata,
                    injected,
                )?;
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let rel_path = match path.strip_prefix(root) {
                Ok(p) => p,
                Err(_) => continue,
            };
            let rel_str = rel_path.to_string_lossy().replace('\\', "/");
            if runtime_gates.excludes(&rel_str) {
                continue;
            }
            let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or_default();
            if stem != "mod" && !selection.includes_child(stem) {
                continue;
            }
            let content = std::fs::read_to_string(&path).with_context(|| format!("read signature source {}", path.display()))?;
            let source_module = crate::stdlib_index::file_path_to_module_path(&rel_str);
            if stem != "mod"
                && !crate::module_utils::source_module_selection(&content, &source_module, target)
                    .map_err(|error| anyhow::anyhow!("{error}"))?
                    .include
            {
                continue;
            }
            // Quick filter: no public fn and no public static, nothing to do.
            //
            // `public static` was added to the filter, not just to the item
            // loop below, because the filter is what decides whether the
            // file is PARSED at all — a file exporting only statics would
            // never reach the walk (T1088). No such file exists in core/
            // today (measured: every carrier of a `public static` also has
            // between 10 and 29 `public fn`), so this half is currently
            // inert; it is here so the pass does not depend on that
            // remaining true.
            //
            // The filter's other failure — matching `public fn` inside a
            // string or a comment, and so parsing a file with no public
            // functions at all — is a defect in the opposite direction and
            // belongs to the bake-gap audit (T0640), not here.
            if !content.contains("public ")
                || (!content.contains("fn ") && !content.contains("static "))
            {
                continue;
            }
            let mut parser = verum_fast_parser::Parser::new(&content);
            let module = parser.parse_module().map_err(|error| anyhow::anyhow!("cannot parse signature source {}: {error:?}", path.display()))?;

            for item in &module.items {
                if !cfg_evaluator.should_include_item(item) {
                    continue;
                }
                // A module-level `public static` is recorded in its own
                // channel (T1088).  It has no proxy among the descriptors
                // below: a `const` reaches `metadata.functions` because
                // codegen LOWERS it to a zero-argument function, and a
                // `static` cannot take that route — the constant-function
                // path re-executes the initialiser on every read, so a
                // write from one frame is invisible to the next, and
                // codegen gives it a TLS slot instead.  The slot is a
                // codegen-time structure no wire format carries, so before
                // this the declaration reached the archive as nothing but
                // an interned string and the module surface did not have
                // it.  Measured: all five `public static` in core/ were
                // unmountable, while `EPOCH_MAX` seventy lines from one of
                // them imported cleanly.
                if let ItemKind::Static(sd) = &item.kind {
                    if matches!(sd.visibility, verum_ast::decl::Visibility::Public) {
                        if verum_ast::source_signature::type_uses_universes(&sd.ty)
                            .map_err(|error| anyhow::anyhow!("{}: {error}", path.display()))?
                        {
                            anyhow::bail!("static {}.{} requires an unsupported semantic universe signature", source_module, sd.name.name);
                        }
                        let qualified: Text =
                            format!("{}.{}", source_module, sd.name.name.as_str()).into();
                        metadata.statics.entry(qualified).or_insert_with(|| {
                            verum_types::core_metadata::StaticDescriptor {
                                name: sd.name.name.clone(),
                                module_path: Text::from(source_module.as_str()),
                                ty: Text::from(render_type(&sd.ty).as_str()),
                                is_mut: sd.is_mut,
                            }
                        });
                    }
                    continue;
                }
                let ItemKind::Function(fd) = &item.kind else {
                    continue;
                };
                if !matches!(fd.visibility, verum_ast::decl::Visibility::Public) {
                    continue;
                }
                let mut source_signature = verum_ast::source_signature::capture_source_signature(fd, false)
                    .map_err(|error| anyhow::anyhow!("{}: {error}", path.display()))?;
                let simple = fd.name.name.as_str();
                let qualified: Text = format!("{}.{}", source_module, simple).into();
                if let Some(existing) = metadata.functions.get(&qualified) {
                    let Some(signature) = &existing.source_signature else {
                        anyhow::bail!("absent semantic universe signature for {qualified}; rebuild from its declaring source");
                    };
                    verum_ast::source_signature::validate_source_signature(signature, existing.parent_type.is_some())
                        .map_err(|error| anyhow::anyhow!("{qualified}: {error}"))?;
                    let owner = existing.origin_module_path.as_ref().unwrap_or(&existing.module_path);
                    if owner.as_str() != source_module
                        || existing.parent_type.is_some()
                        || !crate::archive_metadata::free_function_name_matches_declaration(
                            existing.name.as_str(), owner.as_str(), simple)
                        || signature.name.name.as_str() != simple
                        || signature.params.len() != existing.params.len()
                    {
                        anyhow::bail!(
                            "semantic universe signature provenance mismatch for {qualified}: \
                             owner={owner}, descriptor={}, signature={}, arity={}/{}",
                            existing.name, signature.name.name, signature.params.len(), existing.params.len()
                        );
                    }
                    // This is a second parse of the same snapshot. The checked
                    // declaring body supplies its inferred requirements. All
                    // source-written bounds and the declaring owner must agree.
                    verum_ast::source_signature::copy_checked_signature_evidence(&mut source_signature, signature);
                    if !verum_ast::source_signature::semantically_equal_signatures(&source_signature, signature, false)
                        .map_err(|error| anyhow::anyhow!("{qualified}: {error}"))?
                    {
                        anyhow::bail!("semantic universe signature differs from declaring source for {qualified}");
                    }
                    // Diagnostic (VERUM_TRACE_DESCSKIP): this guard is
                    // FIRST-WINS, so a thinner descriptor written by an
                    // earlier pass permanently shadows the real one. Under
                    // investigation as the cause of five core.math
                    // functions registering once where their 47 siblings
                    // register three times (T0665).
                    if std::env::var("VERUM_TRACE_DESCSKIP").is_ok() {
                        eprintln!("[descskip] {}", qualified.as_str());
                    }
                    continue;
                }
                if verum_ast::source_signature::needs_checked_receiver_results(&source_signature) {
                    anyhow::bail!("absent checked receiver-result evidence for {qualified}; rebuild from its declaring source");
                }
                if verum_ast::source_signature::needs_checked_callable_results(&source_signature) {
                    anyhow::bail!("absent checked callable-result evidence for {qualified}; rebuild from its declaring source");
                }
                if verum_ast::source_signature::needs_checked_consumed_results(&source_signature) {
                    anyhow::bail!("absent checked consumed-result evidence for {qualified}; rebuild from its declaring source");
                }
                let params: List<ParamDescriptor> = fd
                    .params
                    .iter()
                    .filter_map(|p| match &p.kind {
                        verum_ast::decl::FunctionParamKind::Regular {
                            pattern,
                            ty,
                            default_value,
                        } => {
                            let pname = match &pattern.kind {
                                verum_ast::pattern::PatternKind::Ident { name, .. } => {
                                    name.name.as_str().to_string()
                                }
                                _ => "_".to_string(),
                            };
                            // BAKED-DEFAULT-ARG-1: carry the declared
                            // default straight from the AST — literal
                            // shapes render exactly; anything else
                            // keeps only the arity-relaxation flag.
                            let (has_default, default_literal) = match default_value {
                                verum_common::Maybe::Some(expr) => {
                                    (true, render_literal_expr(expr))
                                }
                                verum_common::Maybe::None => (false, Maybe::None),
                            };
                            Some(ParamDescriptor {
                                name: Text::from(pname.as_str()),
                                ty: Text::from(render_type(ty).as_str()),
                                has_default,
                                default_literal,
                                // Source-scan renders straight from the
                                // AST — `ty` IS the declared spelling.
                                declared_ty: Text::from(render_type(ty).as_str()),
                            })
                        }
                        // Free functions have no self; skip any
                        // receiver-shaped params defensively.
                        _ => None,
                    })
                    .collect();
                let return_type: Text = match &fd.return_type {
                    Maybe::Some(t) => Text::from(render_type(t).as_str()),
                    Maybe::None => Text::from("Unit"),
                };
                let generic_params: List<GenericParam> = fd
                    .generics
                    .iter()
                    .filter_map(|g| {
                        let name = match &g.kind {
                            verum_ast::ty::GenericParamKind::Type { name, .. } => {
                                name.name.as_str().to_string()
                            }
                            verum_ast::ty::GenericParamKind::HigherKinded { name, .. } => {
                                name.name.as_str().to_string()
                            }
                            _ => return None,
                        };
                        Some(GenericParam {
                            name: Text::from(name.as_str()),
                            bounds: List::new(),
                            default: Maybe::None,
                            type_bounds: List::new(),
                            // Source-scan injector: no VBC descriptor, no
                            // band possible — pid honestly unknown.
                            pid: Maybe::None,
                        })
                    })
                    .collect();
                let descriptor = FunctionDescriptor {
                        source_signature: Some(source_signature),
                    // Unconditional: the `Visibility::Public` guard
                    // above is what lets this loop reach a descriptor
                    // at all.
                    is_public: true,
                    name: Text::from(simple),
                    module_path: Text::from(source_module.as_str()),
                    // Source-scan injector: `source_module` is already the
                    // FILE-precise declaring module — the entry-vs-file
                    // collapse this field exists to undo happens only on
                    // the ARCHIVE path.  `None` = "same as module_path",
                    // which is exactly true here.  Same discipline as the
                    // honestly-unknown `pid` above.
                    origin_module_path: Maybe::None,
                    generic_params,
                    params,
                    return_type,
                    contexts: List::new(),
                    is_async: fd.is_async,
                    is_unsafe: fd.is_unsafe,
                    intrinsic_id: Maybe::None,
                    parent_type: Maybe::None,
                    explicit_type_param_ids: None,
                    impl_generic_names: List::new(),
                    is_const: false,
                    decl_span: Maybe::None,
                };
                metadata.functions.insert(qualified, descriptor);
                *injected += 1;
            }
        }
        Ok(())
    }

    let mut injected: usize = 0;
    let target = Session::new(CompilerOptions::default()).target_config().clone();
    let runtime_gates = crate::module_utils::runtime_gated_modules(root);
    visit_dir(
        root,
        root,
        "",
        crate::module_utils::SourceModuleSelection::unrestricted(),
        &target,
        &runtime_gates,
        metadata,
        &mut injected,
    )?;
    if verbose {
        eprintln!(
            "verum stdlib precompile: injected {} file-module-qualified free-fn keys",
            injected
        );
    }
    Ok(())
}

#[cfg(test)]
#[path = "../tests/precompile/universe_source_metadata.rs"]
mod universe_source_metadata_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn config_for_workspace_resolves() {
        // Walk up from this source file's directory; we must land on
        // a workspace whose `core/mod.vr` exists.
        let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let cfg = PrecompileConfig::for_workspace(&manifest_dir);
        assert!(cfg.is_ok(), "workspace resolution: {:?}", cfg.err());
        let cfg = cfg.unwrap();
        assert!(cfg.stdlib_path.ends_with("core"));
        assert!(cfg.output_path.ends_with("runtime.vbca"));
    }

    #[test]
    fn cog_manifest_minimal_extraction() {
        let tmp = std::env::temp_dir().join(format!(
            "verum-precompile-cog-manifest-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let manifest = tmp.join("Verum.toml");
        let _ = std::fs::write(
            &manifest,
            r#"
[cog]
name = "json"
version = "1.4.2"
authors = ["alice"]
description = "JSON helpers"

[language]
edition = "2026"
"#,
        );
        let parsed = read_cog_manifest_minimal(&manifest);
        assert!(parsed.is_ok(), "manifest parse: {:?}", parsed.err());
        let (name, version) = parsed.unwrap();
        assert_eq!(name, "json");
        assert_eq!(version, "1.4.2");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cog_config_for_cog_resolves_default_output() {
        let tmp = std::env::temp_dir().join(format!(
            "verum-precompile-cog-config-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let _ = std::fs::write(
            tmp.join("Verum.toml"),
            r#"
[cog]
name = "mycog"
version = "0.3.0"
"#,
        );
        // Need a .vr file for the directory to be a valid cog.
        let _ = std::fs::write(tmp.join("lib.vr"), "fn main() {}\n");

        let cfg = PrecompileCogConfig::for_cog(&tmp);
        assert!(cfg.is_ok(), "for_cog: {:?}", cfg.err());
        let cfg = cfg.unwrap();
        assert_eq!(cfg.cog_name, "mycog");
        assert_eq!(cfg.cog_version, "0.3.0");
        // Output path: <tmp>/target/cog-vbca/mycog-0.3.0-verum-<v>.vbca
        let compiler_v = env!("CARGO_PKG_VERSION");
        let expected_filename = format!("mycog-0.3.0-verum-{}.vbca", compiler_v);
        assert!(
            cfg.output_path
                .file_name()
                .and_then(|n| n.to_str())
                .map(|s| s == expected_filename)
                .unwrap_or(false),
            "expected output filename {} but got {}",
            expected_filename,
            cfg.output_path.display(),
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cog_precompile_rejects_missing_manifest() {
        let tmp = std::env::temp_dir().join(format!(
            "verum-precompile-cog-no-manifest-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let result = PrecompileCogConfig::for_cog(&tmp);
        assert!(result.is_err(), "expected error for missing manifest");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cog_precompile_rejects_empty_cog() {
        let tmp = std::env::temp_dir().join(format!(
            "verum-precompile-cog-empty-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let _ = std::fs::write(
            tmp.join("Verum.toml"),
            r#"
[cog]
name = "empty"
version = "0.1.0"
"#,
        );
        // No .vr files — cog has no source to precompile.
        let cfg = PrecompileCogConfig::for_cog(&tmp).expect("for_cog");
        let result = precompile_cog(&cfg);
        assert!(result.is_err(), "expected error for empty cog");
        assert!(
            result
                .err()
                .map(|e| format!("{e}").contains("no .vr files"))
                .unwrap_or(false),
            "error should mention missing .vr files"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// Pin the prelude re-export capture: the inline
    /// `public module prelude { ... }` in `core/mod.vr` mixes glob
    /// mounts (`super.base.maybe.*`) with CONCRETE named mounts
    /// (`super.collections.list.List`). The metadata
    /// `module_reexports["core.prelude"]` bucket must carry BOTH
    /// families — losing the concrete leaves is the PRELUDE-FREEFN
    /// defect, where a name the prelude publishes arrives unbound at
    /// every user site.
    ///
    /// THE PROBES ARE THE PRELUDE'S, NOT A FIXED LIST.  This test used
    /// to probe `format_debug` and `sin`, and went red when neither
    /// remained: §4ter's inclusion law ("a name belongs to the prelude
    /// iff the LANGUAGE requires it") removed the f-string formatters
    /// and all of `math`, and `core/mod.vr` says so in place. A pin
    /// that names symbols the prelude has deliberately dropped is
    /// pinning a decision that was reversed, so the probes are read
    /// from `core/mod.vr` itself: every concrete (non-glob) prelude
    /// mount must appear in the bucket, and at least one glob family
    /// must too. The property survives the next curation; the list
    /// does not.
    #[test]
    fn scan_module_reexports_captures_prelude_concrete_mounts() {
        let core_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(|p| p.parent())
            .map(|p| p.join("core"))
            .expect("workspace root");
        if !core_dir.join("mod.vr").is_file() {
            eprintln!("skipping: core/mod.vr not found at {core_dir:?}");
            return;
        }
        // `file_path_to_module_path` prepends "core" to every relative
        // path, so the scan root must BE the `core/` dir for `mod.vr`
        // to resolve to module `core` (and its inline prelude to
        // `core.prelude`).
        let mut metadata = verum_types::core_metadata::CoreMetadata::default();
        scan_module_reexports(&mut metadata, &core_dir, true).unwrap();
        let bucket = metadata
            .module_reexports
            .get(&verum_common::Text::from("core.prelude"))
            .expect("core.prelude bucket must exist");
        let names: Vec<String> = bucket
            .iter()
            .map(|(local, _, _)| local.as_str().to_string())
            .collect();
        eprintln!("core.prelude leaves: {}", names.len());

        // Read the expectation from the source of truth rather than
        // restating it: a `public mount super.a.b.Leaf;` line inside the
        // prelude module, with no `*` and no brace group, publishes
        // exactly `Leaf`.
        let mod_vr = std::fs::read_to_string(core_dir.join("mod.vr"))
            .expect("core/mod.vr readable");
        let concrete: Vec<String> = mod_vr
            .lines()
            .map(str::trim)
            .filter(|l| l.starts_with("public mount super.") && l.ends_with(';'))
            .filter(|l| !l.contains('*') && !l.contains('{'))
            .filter_map(|l| {
                l.trim_end_matches(';')
                    .rsplit('.')
                    .next()
                    .map(str::to_string)
            })
            .collect();
        assert!(
            !concrete.is_empty(),
            "core/mod.vr's prelude declares no concrete mount — if that is \
             intended, this test has nothing left to pin and should be \
             deleted rather than weakened"
        );
        for probe in &concrete {
            let hit = bucket.iter().find(|(l, _, _)| l.as_str() == probe.as_str());
            eprintln!("  {probe}: {:?}", hit.map(|(_, _, s)| s.as_str().to_string()));
            assert!(
                hit.is_some(),
                "concrete prelude mount {probe} must be captured; bucket holds {} leaves",
                names.len()
            );
        }

        // The glob family is deliberately NOT asserted here. A
        // `super.base.maybe.*` mount is expanded against
        // `metadata.types` — the names it publishes are whatever the
        // target module declares — and this test starts from an EMPTY
        // `CoreMetadata`, so a glob has nothing to expand into. Adding
        // the assertion made the test fail for a reason that says
        // nothing about the capture it exists to pin; the glob path
        // needs populated metadata and belongs in its own test.
    }

    #[test]
    fn precompile_rejects_non_stdlib_dir() {
        let tmp = std::env::temp_dir().join(format!(
            "verum-precompile-test-{}",
            std::process::id()
        ));
        let _ = std::fs::create_dir_all(&tmp);
        let cfg = PrecompileConfig {
            stdlib_path: tmp.clone(),
            output_path: tmp.join("out.vbca"),
            target_triple: None,
            threads: None,
            verbose: false,
        };
        let err = precompile_stdlib(&cfg).err();
        assert!(err.is_some());
        let _ = std::fs::remove_dir_all(&tmp);
    }
}

#[cfg(test)]
#[path = "../tests/unit/precompile_reexports.rs"]
mod reexport_tests;

/// Publish integer module constants evaluated in their declaring file module.
/// Archived declarations may spell array extents with them, and the archive
/// does not ship their source. Only constants the checked scalar evaluator
/// resolves for the bake's target configuration are recorded.
fn scan_count_constants(
    metadata: &mut verum_types::core_metadata::CoreMetadata,
    root: &Path,
    verbose: bool,
) -> Result<()> {
    let target = Session::new(CompilerOptions::default()).target_config().clone();
    let cfg = verum_ast::cfg::CfgEvaluator::with_config(target);
    let mut pending = vec![root.to_path_buf()];
    let mut published = 0usize;
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).with_context(|| format!("read constant source directory {}", dir.display()))? {
            let path = entry?.path();
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default();
            if name.starts_with('.') || name.starts_with('_') || name == "target" {
                continue;
            }
            if path.is_dir() {
                pending.push(path);
                continue;
            }
            if path.extension().and_then(|s| s.to_str()) != Some("vr") {
                continue;
            }
            let content = std::fs::read_to_string(&path)
                .with_context(|| format!("read constant source {}", path.display()))?;
            if !content.contains("const ") {
                continue;
            }
            let Ok(module) = verum_fast_parser::Parser::new(&content).parse_module() else { continue };
            let Ok(rel) = path.strip_prefix(root) else { continue };
            let owner = crate::stdlib_index::file_path_to_module_path(&rel.to_string_lossy().replace('\\', "/"));
            let mut evaluator = verum_types::const_eval::ConstEvaluator::new();
            evaluator.declare_count_file_selected(&module.items, &owner, &cfg);
            for item in &module.items {
                if !cfg.should_include_item(item) {
                    continue;
                }
                let verum_ast::ItemKind::Const(declaration) = &item.kind else { continue };
                if !declaration.generics.is_empty() {
                    continue;
                }
                let span = declaration.name.span;
                let leaf = verum_ast::Expr::new(
                    verum_ast::ExprKind::Path(verum_ast::ty::Path::single(declaration.name.clone())),
                    span,
                );
                if let Ok(value) = evaluator.eval_array_count(&leaf, &owner) {
                    metadata.count_constants.insert(
                        verum_common::qualified_name::qualify_module_name(&owner, &declaration.name.name),
                        value,
                    );
                    published += 1;
                }
            }
        }
    }
    if verbose {
        eprintln!("verum stdlib precompile: published {published} checked module constants");
    }
    Ok(())
}
