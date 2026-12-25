use super::*;

const MAIN: &str = "mount dependency.answer;\nfn read() -> Int { answer() }";
const FILE: &str = "public fn answer() -> Int { 42 }";

async fn answer_line(studio: &Studio) -> u64 {
    let reply = studio
        .call(
            "language.request",
            json!({
                "path": "main.vr", "source": MAIN, "method": "textDocument/definition",
                "position": {"line": 1, "character": 20}
            }),
        )
        .await
        .unwrap();
    let target = &reply["result"];
    assert!(
        target["uri"].as_str().unwrap().ends_with("/dependency.vr"),
        "{reply:#}"
    );
    assert_eq!(target["range"]["start"]["character"], 10);
    assert_eq!(target["range"]["end"]["character"], 16);
    target["range"]["start"]["line"].as_u64().unwrap()
}

#[tokio::test]
async fn closed_preview_does_not_mask_a_moved_declaration_on_disk() {
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("dependency.vr");
    std::fs::write(&path, FILE).unwrap();
    let studio = studio(root.path());
    assert_eq!(answer_line(&studio).await, 0);
    let request = json!({
        "path":"dependency.vr", "method":"peek","source":FILE,
        "position":{"line":0,"character":10}
    });
    let preview = studio
        .call("language.request", request.clone())
        .await
        .unwrap();
    assert_eq!(preview["source_mode"], "source");
    assert_eq!(
        preview["source_hash"],
        verum_workbench::workspace::digest(FILE.as_bytes()).as_str()
    );
    assert!(preview["result"]["contents"].to_string().contains("answer"));

    let mut outside = request;
    outside["position"]["line"] = json!(9);
    assert!(studio.call("language.request", outside).await.is_err());
    let project = studio.call("project.inspect", json!({})).await.unwrap();
    let open = project["analysis"]["documents"].as_array().unwrap();
    assert_eq!(open.len(), 1, "{project:#}");
    assert_eq!(
        open[0]["source_hash"],
        verum_workbench::workspace::digest(MAIN.as_bytes()).as_str()
    );

    // The old coordinates are still in bounds, but now point at a comment.
    std::fs::write(&path, format!("// moved to a later line\n\n{FILE}")).unwrap();
    assert_eq!(answer_line(&studio).await, 2);
}

#[tokio::test]
async fn preview_borrows_only_the_exact_active_revision_without_replacing_or_closing_it() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("dependency.vr"), FILE).unwrap();
    let studio = studio(root.path());
    let draft = format!("// editor only\n{FILE}");
    let open = json!({"path":"dependency.vr", "source":draft});
    let before = studio.call("language.request", open.clone()).await.unwrap();
    let request = json!({
        "path":"dependency.vr", "source":draft, "method":"peek",
        "position":{"line":1,"character":10}
    });
    let borrowed = studio
        .call("language.request", request.clone())
        .await
        .unwrap();
    assert_eq!(borrowed["version"], before["version"]);
    assert_eq!(borrowed["source_hash"], before["source_hash"]);
    let mut stale = request.clone();
    stale["source"] = json!(FILE);
    stale["position"]["line"] = json!(0);
    let mut other_mode = request;
    other_mode["source_mode"] = json!("script");
    for conflict in [stale, other_mode] {
        let err = studio.call("language.request", conflict).await.unwrap_err();
        assert!(
            err.to_string().contains("Another source revision or mode"),
            "{err}"
        );
    }
    assert_eq!(answer_line(&studio).await, 1);
    let after = studio.call("language.request", open).await.unwrap();
    assert_eq!(after["version"], before["version"]);
}
