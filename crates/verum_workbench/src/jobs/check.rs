//! Bounded check evidence. Preserve LSP ranges, related locations and help as
//! one unit. A partial edit or a location stripped of its owner is unusable.
use super::{ExecutionPlan, OperationKind};
use serde_json::{Value, json};
use std::path::Path;
use tower_lsp::lsp_types::Url;
use verum_common::source_mode::SourceMode;

const MAX_ENTRIES: usize = 64;
const MAX_BYTES: usize = 48 * 1024;
const SCHEMA: &str = "verum-check-snapshot/1";

/// The service can reuse an open document. Bind both the warm and transient
/// paths to the actual operation before treating its reply as a check result.
pub(super) fn project(
    snapshot: &mut Value,
    uri: &Url,
    hash: &str,
    mode: SourceMode,
) -> Option<Value> {
    if snapshot["schema"] != SCHEMA
        || snapshot["uri"] != uri.as_str()
        || snapshot["source_hash"] != hash
        || snapshot["source_mode"] != json!(mode)
    {
        return None;
    }
    let ok = snapshot["ok"].as_bool()?;
    if ok != (snapshot["parsed"].as_bool()? && snapshot["error_count"].as_u64()? == 0) {
        return None;
    }
    let local = snapshot["diagnostics"].as_array()?.len();
    let dependencies = snapshot["dependency_diagnostics"].as_array()?.len();
    let mut result = json!({
        "schema":SCHEMA, "uri":uri, "source_hash":hash, "source_mode":mode,
        "version":snapshot["version"].as_i64()?, "parsed":snapshot["parsed"],
        "project_revision":snapshot["project_revision"], "analysis_scope":snapshot["analysis_scope"],
        "library_metadata":snapshot["library_metadata"], "ok":ok,
        "error_count":snapshot["error_count"].as_u64()?, "warning_count":snapshot["warning_count"].as_u64()?,
        "position_encoding":"utf-16", "saved":false, "diagnostics":[], "dependency_diagnostics":[],
        "local_total":local, "dependency_total":dependencies, "truncated":false
    });
    // A fixed-size writer bounds work for an unusually long diagnostic.
    // Leave space for array separators and the final truncation flag.
    let mut buffer = verum_common::List::from_elem(0u8, MAX_BYTES - MAX_ENTRIES);
    let mut space = buffer.as_mut_slice();
    serde_json::to_writer(&mut space, &result).ok()?;
    let mut count = 0;
    // Keep errors ahead of warnings, including errors in imported documents.
    for errors in [true, false] {
        for key in ["diagnostics", "dependency_diagnostics"] {
            let target = result[key].as_array_mut()?;
            for item in snapshot[key].as_array_mut()? {
                if count == MAX_ENTRIES || space.is_empty() {
                    break;
                }
                if item.is_null() {
                    continue;
                }
                let diagnostic = if key == "diagnostics" {
                    &*item
                } else {
                    &item["diagnostic"]
                };
                if (diagnostic["severity"] == 1) != errors {
                    continue;
                }
                if serde_json::to_writer(&mut space, &*item).is_err() {
                    break;
                }
                target.push(item.take());
                count += 1;
            }
        }
    }
    result["truncated"] = json!(count != local + dependencies);
    Some(result)
}

/// Never promote a retained result to a new analysis. Only keep diagnostics
/// bound to the archived input and a completed check, within the live budget.
pub(super) fn restore(
    mut saved: Value,
    root: &Path,
    plan: &ExecutionPlan,
    status: &str,
    exit: Option<i32>,
) -> Option<Value> {
    if plan.kind != OperationKind::Check
        || !matches!((status, exit), ("succeeded", Some(0)) | ("failed", Some(1)))
        || saved["ok"] != (status == "succeeded")
    {
        return None;
    }
    let uri = Url::from_file_path(root.join(plan.path.as_str())).ok()?;
    let mut checked = project(
        &mut saved,
        &uri,
        plan.source_hash.as_str(),
        plan.source_mode?,
    )?;
    for key in ["local_total", "dependency_total"] {
        if saved[key].as_u64()? < checked[key].as_u64()? {
            return None;
        }
        if saved[key] != checked[key] {
            checked["truncated"] = json!(true);
        }
        checked[key] = saved[key].take();
    }
    checked["saved"] = json!(true);
    Some(checked)
}
