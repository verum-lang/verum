//! Validated operation contracts shared by browser, agent tools and receipts.
use crate::workspace::{SOURCE_LIMIT, digest};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::path::{Path, PathBuf};
use verum_common::Text;
use verum_common::source_mode::SourceMode;
use verum_source_proof::SourceProfile;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum OperationKind {
    Run,
    Check,
    Proof,
    Test,
}

/// The CLI owns permission parsing and enforcement. These are its override
/// modes, not an OS sandbox or a second permission implementation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum RunPermissions {
    Source,
    DenyAll,
    AllowAll,
}

impl RunPermissions {
    pub fn cli_flag(self) -> Option<&'static str> {
        match self {
            Self::Source => None,
            Self::DenyAll => Some("--deny-all"),
            Self::AllowAll => Some("--allow-all"),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ExecutionPlan {
    /// None on retained legacy receipts means the parsing policy was unrecorded.
    #[serde(default)]
    pub source_mode: Option<SourceMode>,
    pub kind: OperationKind,
    pub path: Text,
    pub source_hash: Text,
    pub executable: PathBuf,
    pub timeout_ms: u64,
    // Missing on old receipts means unrecorded, not a known permission mode.
    #[serde(default)]
    pub permissions: Option<RunPermissions>,
    #[serde(default)]
    pub runtime_diagnostics: Option<bool>,
    #[serde(default)]
    pub declaration: Option<Text>,
    #[serde(default)]
    pub proof_profile: Option<SourceProfile>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_requires: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub test_filter: Option<Text>,
}

impl ExecutionPlan {
    pub fn parse(params: &Value, verum: &Path, proof: &Path) -> Result<Self> {
        let kind: OperationKind = serde_json::from_value(params["kind"].clone())
            .context("Expected operation kind: run, check, proof or test")?;
        let source = if kind == OperationKind::Test {
            params.get("source").and_then(Value::as_str).unwrap_or("")
        } else {
            params["source"].as_str().context("Expected source")?
        };
        let source_mode: SourceMode = params.get("source_mode")
            .map(|value| serde_json::from_value(value.clone())).transpose()?
            .unwrap_or_default();
        ensure!(kind != OperationKind::Proof || source_mode == SourceMode::Source,
            "Source proof replay requires source-declared parsing mode");
        ensure!(source.len() <= SOURCE_LIMIT, "Source exceeds limit");
        let path = if kind == OperationKind::Test {
            params.get("path").and_then(Value::as_str).unwrap_or(".")
        } else {
            params["path"].as_str().context("Expected source path")?
        };
        let timeout_ms = match params.get("timeout_ms") {
            None => 60_000,
            Some(value) => value.as_u64().context("Timeout must be an integer")?,
        };
        ensure!(
            (1..=300_000).contains(&timeout_ms),
            "Timeout must be 1..300000 milliseconds"
        );
        let permissions = if kind == OperationKind::Run {
            Some(match params.get("permissions") {
                None => RunPermissions::Source,
                Some(value) => serde_json::from_value(value.clone())
                    .context("Run permissions must be source, deny-all or allow-all")?,
            })
        } else {
            ensure!(
                params.get("permissions").is_none(),
                "Permissions apply only to script runs"
            );
            None
        };
        let declaration = if kind == OperationKind::Proof {
            Some(
                params["declaration"]
                    .as_str()
                    .filter(|name| !name.trim().is_empty())
                    .context("Choose a proof declaration")?
                    .into(),
            )
        } else {
            ensure!(
                params.get("declaration").is_none(),
                "A declaration applies only to proof checks"
            );
            None
        };
        let proof_profile = if kind == OperationKind::Proof {
            Some(match params.get("proof_profile") {
                None => SourceProfile::default(),
                Some(value) => serde_json::from_value(value.clone())
                    .context("Choose a supported source proof profile")?,
            })
        } else {
            ensure!(params.get("proof_profile").is_none(), "A proof profile applies only to proof checks");
            None
        };
        let check_requires = params.get("check_requires").map(|value| {
            ensure!(proof_profile == Some(SourceProfile::Finite),
                "Input existence applies only to finite source contracts");
            value.as_bool().context("check_requires must be a boolean")
        }).transpose()?;
        let runtime_diagnostics = if kind == OperationKind::Run {
            Some(match params.get("runtime_diagnostics") {
                None => false,
                Some(value) => value.as_bool().context("Runtime diagnostics must be a boolean")?,
            })
        } else {
            ensure!(params.get("runtime_diagnostics").is_none(),
                "Runtime diagnostics apply only to interpreter runs");
            None
        };
        let test_filter = if kind == OperationKind::Test {
            params
                .get("filter")
                .or_else(|| params.get("test_filter"))
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| {
                    ensure!(s.len() <= 256, "Test filter exceeds 256 characters");
                    Ok::<_, anyhow::Error>(Text::from(s))
                })
                .transpose()?
        } else {
            ensure!(
                params.get("filter").is_none() && params.get("test_filter").is_none(),
                "Test filter applies only to test runs"
            );
            None
        };
        Ok(Self {
            source_mode: Some(source_mode),
            kind,
            path: path.into(),
            source_hash: digest(source.as_bytes()),
            executable: if kind == OperationKind::Proof {
                proof
            } else {
                verum
            }
            .into(),
            timeout_ms,
            permissions,
            runtime_diagnostics,
            declaration,
            proof_profile,
            check_requires,
            test_filter,
        })
    }
}
