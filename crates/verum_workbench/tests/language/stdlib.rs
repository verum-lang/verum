use serde_json::{Value, json};
use verum_common::{List, ResourceDiscipline, Text};
use verum_lsp::{library_metadata::LibraryMetadata, library_source::LibrarySources};
use verum_types::core_metadata::{
    CORE_METADATA_VERSION, CoreMetadata, TypeDescriptor, TypeDescriptorKind, encode_metadata,
};
use verum_workbench::{Config, Studio, workspace::digest};

const ARCHIVE: &[u8] = b"studio-navigation-test";
const UNITS: &str = "/// A count in whole units.\npublic type Count is Int;\n";
const WRAPPER: &str = "mount core.units.{Count};\npublic fn echo(x: Count) -> Count { x }\n";

fn uri(file: &str) -> Text {
    format!("verum-stdlib://{}/core/{file}", digest(ARCHIVE)).into()
}

fn studio(root: &std::path::Path) -> Studio {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata.types.insert(
        "Count".into(),
        TypeDescriptor {
            source_declaration: None,
            name: "Count".into(),
            module_path: "core.units".into(),
            origin_module_path: None,
            generic_params: List::new(),
            kind: TypeDescriptorKind::Alias {
                target: "Int".into(),
            },
            size: None,
            alignment: None,
            methods: List::new(),
            implements: List::new(),
            decl_span: None,
            is_transparent_wrapper: false,
            resource_discipline: ResourceDiscipline::default(),
            is_public: true,
        },
    );
    let library = LibraryMetadata::decode(&encode_metadata(&metadata).unwrap())
        .unwrap()
        .with_sources(LibrarySources::new(ARCHIVE, |relative| match relative {
            "units.vr" => Some(UNITS),
            "math/wrapper.vr" => Some(WRAPPER),
            _ => None,
        }))
        .unwrap();
    Studio::open_with_library(
        Config {
            workspace: root.to_path_buf(),
            verum: "verum".into(),
            proof: "verum-source-replay".into(),
            codex: "codex".into(),
            port: 0,
        },
        Some(library),
    )
    .unwrap()
}

#[tokio::test]
async fn studio_sdk_navigation_opens_exact_sources_and_nested_definitions() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let path = uri("math/wrapper.vr");
    let source = studio
        .call("language.source", json!({"uri":path}))
        .await
        .unwrap();
    assert_eq!(
        source,
        json!({"uri":path,"text":WRAPPER,"languageId":"verum"})
    );
    let definition = studio.call("language.request", json!({
        "path":path, "method":"textDocument/definition",
        "position":{"line":1,"character":WRAPPER.lines().nth(1).unwrap().find("Count").unwrap()}
    })).await.unwrap();
    assert_eq!(
        definition["source_hash"],
        digest(WRAPPER.as_bytes()).as_str()
    );
    assert_eq!(definition["source_mode"], "source");
    assert_eq!(definition["version"], 1);
    let target = &definition["result"];
    assert_eq!(target["uri"], uri("units.vr").as_str(), "{definition}");
    assert_eq!(target["range"]["start"]["line"], 1);
    let text = studio
        .call("language.source", json!({"uri":target["uri"]}))
        .await
        .unwrap();
    assert_eq!(text["text"], UNITS);
    for method in [
        "textDocument/documentSymbol",
        "textDocument/semanticTokens/full",
        "textDocument/foldingRange",
    ] {
        let reply = studio
            .call("language.request", json!({"path":path,"method":method}))
            .await
            .unwrap();
        assert_eq!(reply["version"], 1);
        assert_eq!(reply["source_hash"], definition["source_hash"]);
    }
    assert!(!root.path().join("core").exists());
}

#[tokio::test]
async fn sdk_navigation_never_becomes_a_workspace_overlay() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let draft = json!({"path":"main.vr","source":"fn answer() -> Int { 12 }"});
    let active = studio.call("language.request", draft.clone()).await.unwrap();
    for file in ["units.vr", "math/wrapper.vr", "units.vr"] {
        let reply = studio
            .call(
                "language.request",
                json!({"path":uri(file), "method":"textDocument/documentSymbol"}),
            )
            .await
            .unwrap();
        assert_eq!(reply["version"], 1);
        assert!(reply["result"].is_array(), "{reply:#}");
    }
    let project = studio.call("project.inspect", json!({})).await.unwrap();
    let documents = project["analysis"]["documents"].as_array().unwrap();
    assert_eq!(documents.len(), 1, "{project:#}");
    assert_eq!(documents[0]["source_hash"], active["source_hash"]);
    let current = studio.call("language.request", draft).await.unwrap();
    assert_eq!(current["version"], active["version"]);
    let reopened = studio
        .call(
            "language.request",
            json!({"path":uri("units.vr"), "method":"textDocument/documentSymbol"}),
        )
        .await
        .unwrap();
    assert_eq!(reopened["source_hash"], digest(UNITS.as_bytes()).as_str());
    assert_eq!(reopened["result"][0]["name"], "Count");
}

#[tokio::test]
async fn studio_sdk_rejects_invalid_versions_overlays_and_workspace_operations() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let path = uri("units.vr");
    for address in [
        uri("not-in-archive.vr"),
        uri("math/../units.vr"),
        uri("math/%2e%2e/units.vr"),
        uri("units.vr?other"),
        uri("units.vr#section"),
        uri("units%2Evr"),
        path.replace(digest(ARCHIVE).as_str(), &"a".repeat(64)),
        "file:///core/units.vr".into(),
    ] {
        assert!(
            studio
                .call("language.source", json!({"uri":address}))
                .await
                .is_err(),
            "{address}"
        );
    }
    for params in [
        json!({"path":path,"method":"textDocument/documentSymbol","source":"fn injected() {}"}),
        json!({"path":path,"method":"textDocument/documentSymbol","source_mode":"script"}),
        json!({"path":path,"method":"textDocument/hover","position":{"line":99,"character":0}}),
        json!({"path":path,"method":"peek","position":{"line":1,"character":12}}),
        json!({"path":path,"method":"textDocument/rename"}),
        json!({"path":path,"method":"textDocument/formatting"}),
        json!({"path":path,"method":"analyze"}),
    ] {
        assert!(
            studio
                .call("language.request", params.clone())
                .await
                .is_err(),
            "{params}"
        );
    }
    let params = json!({"uri":path,"text":"fn injected() {}"});
    assert!(studio.call("language.source", params).await.is_err());
    let params = json!({"path":path,"source":"fn injected() {}","expected_hash":Value::Null});
    for method in ["workspace.write", "workspace.read"] {
        let err = studio.call(method, params.clone()).await.unwrap_err();
        assert!(err.to_string().contains("read-only"), "{err}");
    }
    let source = studio
        .call("language.source", json!({"uri":path}))
        .await
        .unwrap();
    assert_eq!(source["text"], UNITS);
    let without = super::studio(root.path());
    assert!(
        without
            .call("language.source", json!({"uri":path}))
            .await
            .is_err()
    );
}

#[cfg(unix)]
#[tokio::test]
async fn studio_sdk_never_opens_the_lookalike_workspace_directory() {
    let root = tempfile::tempdir().unwrap();
    let path = uri("units.vr");
    let file = root.path().join(&path);
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    std::fs::write(&file, "workspace file").unwrap();
    let studio = studio(root.path());
    let source = studio
        .call("language.source", json!({"uri":path}))
        .await
        .unwrap();
    assert_eq!(source["text"], UNITS);
    let params =
        json!({"path":path,"source":"replacement","expected_hash":digest(b"workspace file")});
    assert!(studio.call("workspace.write", params).await.is_err());
    assert_eq!(std::fs::read_to_string(file).unwrap(), "workspace file");
}
