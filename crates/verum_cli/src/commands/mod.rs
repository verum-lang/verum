pub mod analyze;
#[cfg(feature = "embedded-verify")]
pub mod audit_gate;
pub mod audit_execution;
pub mod audit_schema_replay;
pub mod bench;
/// `verum benchmark` subcommand — head-to-head comparison surface
/// (#83). Runs the configured suite against one or more systems
/// (Verum / Coq / Lean4 / Isabelle / Agda) and emits a typed
/// comparison matrix.
#[cfg(feature = "embedded-verify")]
pub mod benchmark;
pub mod build;
pub mod cache;
#[cfg(feature = "embedded-verify")]
pub mod cache_closure;
#[cfg(feature = "embedded-verify")]
pub mod cert_replay;
pub mod check;
pub mod check_proof;
pub mod clean;
/// `verum cog precompile` — Phase 12 of the precompiled-stdlib
/// archive epic. Wires `verum_compiler::precompile::precompile_cog`
/// through the CLI surface to produce a `.vbca` artefact for a
/// single cog directory ready for registry distribution.
pub mod cog_precompile;
/// `verum cog reproduce` — Phase 15 of the precompiled-stdlib
/// archive epic. Verifies that a registry-distributed `.vbca`
/// matches the byte-identical output of locally precompiling the
/// advertised source.  Detects registry tampering and codegen
/// reproducibility regressions.
pub mod cog_reproduce;
/// `verum cog-registry` subcommand — interact with the cog
/// distribution registry: publish / lookup / search / verify /
/// multi-mirror consensus check.
#[cfg(feature = "embedded-verify")]
pub mod cog_registry;
pub mod config;
#[cfg(feature = "embedded-verify")]
pub mod cubical;
#[cfg(feature = "embedded-ide")]
pub mod dap;
pub mod deps;
pub(crate) mod component;
pub mod developer;
pub(crate) mod studio;
pub mod arch;
pub mod diagnose;
pub mod diff_tiers;
pub mod inspect;
pub mod serve_agent;
pub mod doc;
/// `verum doc-render` subcommand — auto-paper generator. Walks
/// every `.vr` file, projects @theorem / @lemma / @corollary /
/// @axiom to typed `DocItem`s, and renders Markdown / LaTeX / HTML
/// via `verum_verification::doc_render::DefaultDocRenderer`.
#[cfg(feature = "embedded-verify")]
pub mod doc_render;
pub mod doctor;
pub mod elaborate_proof;
pub mod explain;
pub mod file;
pub mod fmt;
#[cfg(feature = "embedded-verify")]
pub mod foreign_import;
pub mod hooks;
pub mod init;
pub mod lex_mask;
pub mod lint;
pub mod lint_baseline;
pub mod lint_cache;
pub mod lint_engine;
pub mod lint_human;
#[cfg(feature = "embedded-verify")]
pub mod llm_tactic;
#[cfg(feature = "embedded-ide")]
pub mod lsp;
pub mod new;
pub mod profile;
#[cfg(feature = "embedded-verify")]
pub mod proof_draft;
pub mod proof_repair;
#[cfg(feature = "embedded-verify")]
pub mod proof_repl;
pub mod run;
#[cfg(feature = "embedded-verify")]
pub mod tactic;
// NOTE: stdlib command removed - stdlib is now compiled automatically via cache system.
// The stdlib.rs file is kept for reference but not exposed in the CLI.
// pub mod stdlib;
/// `verum stdlib precompile` — Phase 4 of the precompiled-stdlib epic.
/// Drives `CompilationPipeline::compile_core` and writes a `.vbca`
/// archive that the compiler binary embeds at build time (Phase 5).
pub mod stdlib_precompile;
/// `verum stdlib install` / `verify` / `list` — #104 endgame.  Installs
/// the on-disk Verum SDK at `~/.verum/sdk-<blake3>/core/` so production
/// binaries can drop the embedded source archive.  Pairs with
/// `verum_compiler::sdk_lookup::SdkLookup` on the consumer side.
pub mod stdlib_install;
pub mod fuzz;
pub mod property;
#[cfg(feature = "embedded-verify")]
pub mod smt_info;
pub mod smt_stats;
pub mod test;
pub mod vbc_version;
#[cfg(feature = "embedded-verify")]
pub mod verify;
#[cfg(feature = "embedded-verify")]
pub mod verify_ladder;
pub mod version;
pub mod watch;
pub mod workspace;

// Cog management commands
pub mod add;
#[cfg(feature = "embedded-verify")]
pub mod audit;
pub mod bridge_discharge;
#[cfg(feature = "embedded-verify")]
pub mod export;
#[cfg(feature = "embedded-verify")]
pub mod extract;
pub mod import;
pub mod owl2;
pub mod publish;
pub mod remove;
pub mod search;
#[cfg(feature = "embedded-verify")]
pub mod smt_check;
pub mod tree;
pub mod update;

/// Source tools share a bounded pool of ordinary workers. Parser and visitor
/// limits are enforced by their traversals, independently of the worker count.
pub(crate) fn source_worker_pool(threads: Option<usize>) -> crate::error::Result<rayon::ThreadPool> {
    let mut pool = rayon::ThreadPoolBuilder::new();
    if let Some(count) = threads {
        pool = pool.num_threads(count.max(1));
    }
    pool.build().map_err(|error| crate::error::CliError::Custom(format!("Source worker pool: {error}")))
}
