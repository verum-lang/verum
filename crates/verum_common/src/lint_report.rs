//! Versioned data exchanged by the CLI lint producer, Studio and LSP.
//! This layer contains the report and its diagnostic projection only.
//! Process ownership, cancellation and input limits stay with the consumer.

use crate::{Maybe, Text};
use lsp_types::{Diagnostic, NumberOrString};
pub use lsp_types::{DiagnosticSeverity, Position, Range, TextEdit};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

#[derive(Debug, Serialize, Deserialize)]
pub struct LintReport {
    pub schema_version: u32,
    pub files: Vec<LintDocument>,
}

impl LintReport {
    pub const SCHEMA_VERSION: u32 = 1;
}

#[derive(Debug, Serialize, Deserialize)]
pub struct LintDocument {
    pub path: PathBuf,
    pub source_hash: String,
    pub parsed: bool,
    pub findings: Vec<Finding>,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Finding {
    pub rule: String,
    pub severity: DiagnosticSeverity,
    pub message: String,
    /// Guidance for the reader. Only the edits carry machine-applicable changes.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suggestion: Maybe<Text>,
    pub position: Option<Position>,
    pub edits: Vec<TextEdit>,
}

impl Finding {
    /// Keep a rule's advice once, even if it is also the entire diagnostic.
    pub fn distinct_suggestion<'a>(message: &str, suggestion: Maybe<&'a str>) -> Maybe<&'a str> {
        suggestion
            .map(str::trim)
            .filter(|text| !text.is_empty() && *text != message.trim())
    }

    pub fn diagnostic(&self) -> Diagnostic {
        let start = self.position.unwrap_or(Position::new(0, 0));
        let mut message = self.message.clone();
        if let Some(hint) = Self::distinct_suggestion(&message, self.suggestion.as_deref()) {
            message.push('\n');
            message.push_str(hint);
        }
        Diagnostic {
            range: Range::new(start, start),
            severity: Some(self.severity),
            code: Some(NumberOrString::String(self.rule.clone())),
            source: Some("verum-lint".into()),
            message,
            ..Default::default()
        }
    }
}
