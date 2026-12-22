use serde_json::{Value, json};
use std::{path::Path, time::Duration};
use verum_workbench::{Config, Studio, workspace::digest};

fn open(root: &Path) -> Studio {
    Studio::open(Config {
        workspace: root.to_owned(),
        verum: "verum".into(),
        proof: "verum-source-replay".into(),
        codex: "codex".into(),
        port: 0,
    })
    .unwrap()
}

async fn check(studio: &Studio, source: &str) -> Value {
    let operation = studio
        .call(
            "operation.start",
            json!({
                "kind":"check", "path":"main.vr", "source":source, "timeout_ms":30_000
            }),
        )
        .await
        .unwrap();
    let args = json!({"id":operation["id"], "expected_source_hash":digest(source.as_bytes())});
    tokio::time::timeout(Duration::from_secs(35), async {
        loop {
            let receipt = studio.call("operation.read", args.clone()).await.unwrap();
            if receipt["status"] != "running" {
                return receipt;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
    })
    .await
    .unwrap()
}

#[tokio::test]
async fn agent_check_reports_the_runtime_requirement_at_the_value_reference() {
    let root = tempfile::tempdir().unwrap();
    let source = "@stub_runtime(SAMPLE)\nfn render(n: Int) -> Int { panic(\"unavailable\") }\nfn main() -> Int { let f = render; f(73) }";
    std::fs::write(root.path().join("main.vr"), source).unwrap();
    let studio = open(root.path());
    let failed = check(&studio, source).await;
    assert_eq!(failed["status"], "failed", "{failed}");
    let report = &failed["check_diagnostics"];
    assert_eq!(report["source_hash"], digest(source.as_bytes()).as_str());
    let error = report["diagnostics"].as_array().unwrap().iter()
        .find(|d| d["code"] == "E434")
        .unwrap_or_else(|| panic!("missing E434 in {report}"));
    assert_eq!(error["range"], json!({
        "start": {"line":2,"character":27},
        "end": {"line":2,"character":33}
    }));
    assert!(error["message"].as_str().unwrap().contains("SAMPLE"));
    assert!(error["data"]["verum"]["help"][0].as_str().unwrap().contains("runtime"));
    let supported = "fn render(n: Int) -> Int { n }\nfn main() -> Int { let f = render; f(73) }";
    let ok = check(&studio, supported).await;
    assert_eq!(ok["status"], "succeeded", "{ok}");
    assert_ne!(ok["source_hash"], failed["source_hash"]);
}

#[tokio::test]
async fn exact_ranges_and_help_survive_the_job_boundary_but_cannot_rebind() {
    let root = tempfile::tempdir().unwrap();
    let valid = "fn main() -> Int { 1 }";
    std::fs::write(root.path().join("main.vr"), valid).unwrap();
    let studio = open(root.path());
    let ok = check(&studio, valid).await;
    assert_eq!(ok["status"], "succeeded", "{ok}");
    assert_eq!(ok["check_diagnostics"]["error_count"], 0);
    assert_eq!(ok["check_diagnostics"]["source_hash"], ok["source_hash"]);
    let prefix = "fn main() -> Int { /* 🧪 */ @vbc(";
    let source = format!("{prefix}TENSOR_REDUCE_AL, 1) }}");
    let bad = check(&studio, &source).await;
    assert_eq!(bad["status"], "failed", "{bad}");
    let result = &bad["check_diagnostics"];
    assert_eq!(result["saved"], false);
    assert_eq!(result["source_hash"], bad["source_hash"]);
    assert_ne!(result["source_hash"], ok["source_hash"]);
    assert_eq!(result["truncated"], false);
    let error = result["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["code"] == "E433")
        .unwrap();
    let start = prefix.encode_utf16().count();
    assert_eq!(
        error["range"],
        json!({
            "start":{"line":0,"character":start},
            "end":{"line":0,"character":start+"TENSOR_REDUCE_AL".len()}
        })
    );
    assert!(
        error["data"]["verum"]["help"][0]
            .as_str()
            .unwrap()
            .contains("TENSOR_REDUCE_ALL")
    );
    drop(studio);
    let args = json!({"id":bad["id"]});
    let restored = open(root.path())
        .call("operation.read", args.clone())
        .await
        .unwrap();
    assert_eq!(restored["check_diagnostics"]["saved"], true);
    assert_eq!(
        restored["check_diagnostics"]["diagnostics"],
        result["diagnostics"]
    );

    let path = Path::new(bad["evidence_path"].as_str().unwrap()).join("receipt.json");
    for state in ["cancelled", "exhausted", "running", "failed"] {
        let mut retained = bad.clone();
        retained["status"] = json!(state);
        if state == "failed" {
            retained["check_diagnostics"]["source_hash"] = ok["source_hash"].clone();
        }
        std::fs::write(&path, serde_json::to_vec(&retained).unwrap()).unwrap();
        let read = open(root.path())
            .call("operation.read", args.clone())
            .await
            .unwrap();
        assert!(read["check_diagnostics"].is_null(), "{state}");
    }
}

#[tokio::test]
async fn dependency_errors_keep_their_own_uri_source_and_positions() {
    let root = tempfile::tempdir().unwrap();
    let dependency = "public type Broken is { public value: /* Ω🙂 */ MissingType };";
    let source = "mount dependency.Broken;\nfn main(value: Broken) -> Int { value.value }";
    std::fs::write(root.path().join("dependency.vr"), dependency).unwrap();
    std::fs::write(root.path().join("main.vr"), source).unwrap();
    let bad = check(&open(root.path()), source).await;
    let result = &bad["check_diagnostics"];
    let foreign = result["dependency_diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| {
            d["diagnostic"]["message"]
                .as_str()
                .unwrap()
                .contains("MissingType")
        })
        .unwrap_or_else(|| panic!("missing dependency error: {bad}"));
    assert!(foreign["uri"].as_str().unwrap().ends_with("/dependency.vr"));
    assert_eq!(
        foreign["source_hash"],
        digest(dependency.as_bytes()).as_str()
    );
    let start = dependency[..dependency.find("MissingType").unwrap()]
        .encode_utf16()
        .count();
    assert_eq!(foreign["diagnostic"]["range"]["start"]["character"], start);
}

#[tokio::test]
async fn truncation_is_explicit_and_preserves_whole_diagnostics() {
    let root = tempfile::tempdir().unwrap();
    let mut source = verum_common::Text::new();
    for n in 0..96 {
        source.push_str(&format!("fn f{n}() -> Int {{ @vbc(SUM, 1) }}\n"));
    }
    std::fs::write(root.path().join("main.vr"), source.as_bytes()).unwrap();
    let bad = check(&open(root.path()), &source).await;
    let result = &bad["check_diagnostics"];
    assert_eq!(result["truncated"], true, "{result}");
    let items = result["diagnostics"].as_array().unwrap();
    assert!(items.len() <= 64 && !items.is_empty());
    assert!(result["local_total"].as_u64().unwrap() > items.len() as u64);
    assert!(
        items
            .iter()
            .all(|d| d["range"]["end"].is_object() && !d["message"].is_null())
    );
    assert!(serde_json::to_vec(result).unwrap().len() <= 48 * 1024);
}
