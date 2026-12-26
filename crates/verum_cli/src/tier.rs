//! Shared execution-tier resolver used by `run`, `test` and `bench`.
//!
//! Keeps the flag semantics identical across commands:
//!  * `--interp` → Tier::Interpret
//!  * `--aot` → Tier::Aot
//!  * `--tier <name>` → resolved via `LanguageFeatureOverrides::tier`
//!  * otherwise → caller-supplied default
//!
//! `--interp` and `--aot` are mutually exclusive in the clap definition;
//! the resolver additionally reports a clean error if the `--tier` value
//! is unknown, and lets each command pin its own default. Project `run`
//! preserves an absent explicit selector so the manifest can choose the
//! tier; file/eval/stdin default to interpretation, and `bench` to AOT.

use crate::error::{CliError, Result};
use std::path::PathBuf;
use std::time::Instant;
use verum_common::Text;

/// Execution tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Tier {
    /// VBC interpreter (Tier 0). In-process, full diagnostics, no LLVM.
    Interpret,
    /// AOT native compilation via LLVM (Tier 1).
    Aot,
}

impl Tier {
    pub fn as_str(self) -> &'static str {
        match self {
            Tier::Interpret => "interpret",
            Tier::Aot => "aot",
        }
    }
}

/// An observed execution boundary, independent of the requested selector.
/// The native routes hand off to the executable. Only its exit status can
/// establish that it ran successfully.
#[derive(Debug, Clone, Copy, serde::Serialize, serde::Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RunRoute {
    Interpreter,
    CachedVbc,
    CompiledAot,
    CachedAot,
    FastCachedAot,
    ProjectInterpreter,
    ProjectCachedVbc,
    ProjectAot,
}

impl RunRoute {
    pub fn tier(self) -> Tier {
        match self {
            Self::Interpreter | Self::CachedVbc | Self::ProjectInterpreter | Self::ProjectCachedVbc => Tier::Interpret,
            Self::CompiledAot | Self::CachedAot | Self::FastCachedAot | Self::ProjectAot => {
                Tier::Aot
            }
        }
    }

    fn scope(self) -> &'static str {
        match self {
            Self::FastCachedAot => "script lookup to native handoff, before LLVM initialization",
            Self::CompiledAot | Self::CachedAot => "file preparation to native handoff",
            Self::ProjectAot => "project preparation to native handoff",
            Self::Interpreter | Self::CachedVbc => "script preparation through VM execution",
            Self::ProjectInterpreter | Self::ProjectCachedVbc => "project preparation through VM execution",
        }
    }
}

// Observers have no say in tier selection or cache eligibility.
#[derive(Debug, Default, clap::Args)]
pub struct RunObservation {
    /// Show timings and the actual execution route on stderr.
    #[arg(long)]
    pub timings: bool,
    /// Private, fresh channel for the diff-tiers parent. Keep both program
    /// streams free of machine markers, even across an exec on Unix.
    #[arg(long, hide = true)]
    execution_receipt: Option<PathBuf>,
}

impl RunObservation {
    pub fn with_timings(timings: bool) -> Self {
        Self {
            timings,
            ..Self::default()
        }
    }

    pub fn start(&self) -> RunClock<'_> {
        self.start_at(self.start_instant())
    }

    /// Carry only the timestamp across the main-to-worker handoff. Disabled
    /// observations still avoid the timer and receipts are emitted once.
    pub(crate) fn start_instant(&self) -> Option<Instant> {
        self.timings.then(Instant::now)
    }

    pub(crate) fn start_at(&self, start: Option<Instant>) -> RunClock<'_> {
        RunClock { observation: self, start }
    }
}

pub struct RunClock<'a> {
    observation: &'a RunObservation,
    start: Option<Instant>,
}

impl RunClock<'_> {
    pub fn finish(self, route: RunRoute) -> Result<()> {
        if let Some(start) = self.start {
            eprintln!(
                "  Run route {route:?} ({}) {:.3} ms",
                route.scope(),
                start.elapsed().as_secs_f64() * 1000.0
            );
        }
        if let Some(path) = &self.observation.execution_receipt {
            let file = std::fs::File::options()
                .write(true)
                .create_new(true)
                .open(path)?;
            serde_json::to_writer(file, &route)?;
        }
        Ok(())
    }
}

/// Context controlling where the tier came from — useful for commands
/// (like `bench`) that treat interpreter and AOT quite differently and
/// want to mention the choice in their output.
#[derive(Debug, Clone, Copy)]
pub struct ResolvedTier {
    pub tier: Tier,
    /// `true` when the user explicitly passed a flag. `false` when we
    /// fell back to the caller-supplied default.
    pub explicit: bool,
}

/// Resolve execution tier from CLI inputs.
///
/// Precedence (highest → lowest):
///  1. `explicit_interp` / `explicit_aot` shortcut flags
///  2. `--tier <NAME>` long form (accepted values: `interpret`,
///  `interpreter`, `aot`)
///  3. `default`
///
/// Returns an error for unknown values or `"check"` (which is a build
/// mode, not an execution tier).
pub fn resolve(
    explicit_interp: bool,
    explicit_aot: bool,
    tier_override: Option<&Text>,
    default: Tier,
) -> Result<ResolvedTier> {
    if explicit_interp {
        return Ok(ResolvedTier {
            tier: Tier::Interpret,
            explicit: true,
        });
    }
    if explicit_aot {
        return Ok(ResolvedTier {
            tier: Tier::Aot,
            explicit: true,
        });
    }
    if let Some(name) = tier_override {
        let tier = match name.as_str() {
            "interpret" | "interpreter" => Tier::Interpret,
            "aot" => Tier::Aot,
            "check" => {
                return Err(CliError::InvalidArgument(
                    "--tier check is a build mode, not an execution tier".into(),
                ));
            }
            other => {
                return Err(CliError::InvalidArgument(format!(
                    "unknown tier `{}` (expected: interpret | aot)",
                    other
                )));
            }
        };
        return Ok(ResolvedTier {
            tier,
            explicit: true,
        });
    }
    Ok(ResolvedTier {
        tier: default,
        explicit: false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shortcut_wins_over_override() {
        let r = resolve(true, false, Some(&"aot".into()), Tier::Aot).unwrap();
        assert_eq!(r.tier, Tier::Interpret);
        assert!(r.explicit);
    }

    #[test]
    fn override_wins_over_default() {
        let r = resolve(false, false, Some(&"interpret".into()), Tier::Aot).unwrap();
        assert_eq!(r.tier, Tier::Interpret);
        assert!(r.explicit);
    }

    #[test]
    fn default_when_nothing_specified() {
        let r = resolve(false, false, None, Tier::Aot).unwrap();
        assert_eq!(r.tier, Tier::Aot);
        assert!(!r.explicit);
    }

    #[test]
    fn check_is_rejected() {
        let err = resolve(false, false, Some(&"check".into()), Tier::Aot);
        assert!(err.is_err());
    }

    #[test]
    fn unknown_tier_is_rejected() {
        let err = resolve(false, false, Some(&"jit".into()), Tier::Aot);
        assert!(err.is_err());
    }
}
