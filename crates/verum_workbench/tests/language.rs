use serde_json::{Value, json};
use verum_workbench::{Config, Studio};

#[path = "language/preview.rs"]
mod preview;

#[path = "language/stdlib.rs"]
mod stdlib;

fn studio(root: &std::path::Path) -> Studio {
    Studio::open(Config {
        workspace: root.to_path_buf(),
        verum: "verum".into(),
        proof: "verum-source-replay".into(),
        codex: "codex".into(),
        port: 0,
    })
    .unwrap()
}

#[tokio::test]
async fn proposal_retains_the_new_vbc_selector_range_and_help() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let before = "fn previous() -> Int { @vbc(SUM, 1) }\n";
    let prefix = "fn added() -> Int { /* 📦 */ @vbc(";
    let after = format!("{before}{prefix}SUM, 1) }}\n");
    let start = prefix.encode_utf16().count();
    let end = start + "SUM".len();
    let range = json!({
        "start": {"line": 1, "character": start},
        "end": {"line": 1, "character": end}
    });

    let analysis = studio
        .call("language.request", json!({"path":"main.vr", "source":after}))
        .await
        .unwrap();
    let added = analysis["result"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["range"] == range && d["code"] == "E433" && d["severity"] == 1)
        .unwrap_or_else(|| panic!("missing selector error: {analysis}"));
    let guidance = &added["data"]["verum"];
    assert!(guidance["help"].as_array().unwrap().iter().any(|h| {
        h.as_str().is_some_and(|s| s.contains("TENSOR_GET_SCALAR"))
    }));

    let verdict = studio
        .call(
            "proposal.verify",
            json!({"path":"main.vr", "before":before, "source":after}),
        )
        .await
        .unwrap();
    let check = &verdict["type_check"];
    assert_eq!(check["ok"], false, "{verdict}");
    assert_eq!(check["errors_before"], 1);
    assert_eq!(check["errors_after"], 2);
    let errors = check["new_diagnostics"].as_array().unwrap();
    assert_eq!(errors.len(), 1, "{check}");
    let error = &errors[0];
    assert_eq!(error["code"], "E433");
    assert_eq!(error["message"], added["message"]);
    assert_eq!(error["line"], 2);
    assert_eq!(error["column"], start + 1);
    assert_eq!(error["end_line"], 2);
    assert_eq!(error["end_column"], end + 1);
    assert_eq!(error["help"], guidance["help"]);
    assert_eq!(error["notes"], guidance["notes"]);

    let unchanged = studio
        .call(
            "proposal.verify",
            json!({"path":"main.vr", "before":after, "source":after}),
        )
        .await
        .unwrap();
    assert_eq!(unchanged["type_check"]["errors_after"], 2);
    assert_eq!(unchanged["type_check"]["new_diagnostics"], json!([]));
}

#[tokio::test]
async fn private_field_diagnostic_points_to_its_provider_and_accepts_its_public_peer() {
    let root = tempfile::tempdir().unwrap();
    let provider = root.path().join("provider.vr");
    let field_line = "    /* 📦 */ stored: Int, public exposed: Int";
    std::fs::write(&provider, format!("public type Boxed is {{\n{field_line}\n}};")).unwrap();
    let studio = studio(root.path());
    for field in ["stored", "exposed"] {
        let prefix = "fn read(x: Boxed) -> Int { /* 🧭 */ x.";
        let source = format!("mount provider.Boxed;\n{prefix}{field} }}");
        let reply = studio.call("language.request", json!({"path":"main.vr", "source":source})).await.unwrap();
        let errors: Vec<_> = reply["result"]["diagnostics"].as_array().unwrap().iter()
            .filter(|item| item["severity"] == 1).collect();
        if field == "exposed" {
            assert!(errors.is_empty(), "{reply:#}");
            continue;
        }
        assert_eq!(errors.len(), 1, "{reply:#}");
        assert_eq!(errors[0]["code"], "E202");
        let range = |start| json!({
            "start":{"line":1,"character":start}, "end":{"line":1,"character":start + field.len()}
        });
        assert_eq!(errors[0]["range"], range(prefix.encode_utf16().count()));
        let related = errors[0]["relatedInformation"].as_array().unwrap();
        assert_eq!(related.len(), 1);
        let uri = tower_lsp::lsp_types::Url::from_file_path(provider.canonicalize().unwrap()).unwrap();
        assert_eq!(related[0]["location"]["uri"], uri.as_str());
        assert_eq!(related[0]["location"]["range"], range(field_line.split_once(field).unwrap().0.encode_utf16().count()));
    }
}

#[tokio::test]
async fn explicit_source_mode_drives_shared_analysis_and_invalidates_same_text() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let source = "let mut i = 0; while i < 3 { i = i + 1; }";
    let mut generations = Vec::new();
    for (mode, parsed) in [("source", false), ("script", true), ("source", false)] {
        let reply = studio.call("language.request", json!({
            "path":"entry.vr", "source":source, "source_mode":mode,
        })).await.unwrap();
        assert_eq!(reply["source_mode"], mode);
        assert_eq!(reply["result"]["source_mode"], mode);
        assert_eq!(reply["result"]["parsed"], parsed, "{reply}");
        if parsed { assert_eq!(reply["result"]["diagnostics"], json!([]), "{reply}"); }
        generations.push(reply["result"]["project_revision"].clone());
        let plan = studio.call("operation.plan", json!({
            "kind":"run", "path":"entry.vr", "source":source, "source_mode":mode,
        })).await.unwrap();
        assert_eq!(plan["source_mode"], mode);
    }
    assert_ne!(generations[0], generations[1]);
    assert_eq!(generations[0], generations[2]);
    assert!(studio.call("language.request", json!({
        "path":"entry.vr", "source":source, "source_mode":"auto-retry",
    })).await.is_err());
}

#[tokio::test]
async fn loose_workspace_keeps_root_files_and_nested_module_owners() {
    let root = tempfile::tempdir().unwrap();
    std::fs::create_dir(root.path().join("src")).unwrap();
    std::fs::write(root.path().join("helper.vr"),
        "public fn answer() -> Int { 42 }").unwrap();
    std::fs::write(root.path().join("src/helper.vr"),
        "public fn answer() -> Bool { true }").unwrap();
    let studio = studio(root.path());
    for (module, result_type, valid) in [
        ("helper", "Int", true),
        ("src.helper", "Bool", true),
        ("src.helper", "Int", false),
    ] {
        let source = format!("mount {module}.{{answer}}; fn main() -> {result_type} {{ answer() }}");
        let analysis = studio.call("language.request", json!({
            "path":"lesson.vr", "source":source,
        })).await.unwrap();
        assert_eq!(analysis["result"]["parsed"], true, "{analysis}");
        let diagnostics = analysis["result"]["diagnostics"].as_array().unwrap();
        if valid {
            assert!(diagnostics.is_empty(), "{analysis}");
        } else {
            assert!(diagnostics.iter().any(|d| {
                let message = d["message"].as_str().unwrap_or("");
                message.contains("Int") && message.contains("Bool")
            }), "a genuine type mismatch is required: {analysis}");
        }
    }
}

#[tokio::test]
async fn script_analysis_uses_compiler_entry_scope_and_original_diagnostic_lines() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    for prefix in ["", "\u{feff}"] {
        let source = format!("{prefix}#!/usr/bin/env verum\nlet value: Int = 42;\nprint(value);\n");
        let valid = studio.call("language.request", json!({
            "path":"script.vr", "source":source,
        })).await.unwrap();
        assert_eq!(valid["result"]["parsed"], true, "{valid}");
        assert_eq!(valid["result"]["diagnostics"], json!([]), "{valid}");

        let malformed = format!("{prefix}#!/usr/bin/env verum\n// original line retained\nlet = ;\n");
        let invalid = studio.call("language.request", json!({
            "path":"script.vr", "source":malformed,
        })).await.unwrap();
        assert_eq!(invalid["result"]["parsed"], false, "{invalid}");
        assert_eq!(invalid["result"]["diagnostics"][0]["range"]["start"]["line"], 2, "{invalid}");
    }
}

#[tokio::test]
async fn closed_script_dependencies_use_the_same_source_parser() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("Verum.toml"), "[cog]\nname='script-project'\n").unwrap();
    std::fs::create_dir(root.path().join("src")).unwrap();
    std::fs::write(root.path().join("src/dependency.vr"),
        "#!/usr/bin/env verum\npublic fn answer() -> Int { 42 }\nprint(answer());\n").unwrap();
    let studio = studio(root.path());
    let analysis = studio.call("language.request", json!({
        "path":"src/main.vr",
        "source":"mount script_project.dependency.{answer}; fn main() -> Int { answer() }",
    })).await.unwrap();
    assert_eq!(analysis["result"]["parsed"], true, "{analysis}");
    assert_eq!(analysis["result"]["diagnostics"], json!([]), "{analysis}");
    assert_eq!(analysis["result"]["bindings"][0]["name"], "answer");
}

#[tokio::test]
async fn actual_lsp_session_shares_revision_diagnostics_architecture_and_navigation() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let source = "type Point is { x: Int, y: Int };\nfn identity(x: Int) -> Int { x }\nfn main() { let value = identity(42); }\n";
    let args = json!({"path":"main.vr", "source":source});
    let analysis = studio.call("language.request", args.clone()).await.unwrap();
    assert_eq!(analysis["result"]["parsed"], true);
    assert_eq!(analysis["result"]["source_hash"], analysis["source_hash"]);
    assert_eq!(
        analysis["result"]["declarations"].as_array().unwrap().len(),
        3
    );
    assert_eq!(analysis["result"]["diagnostics"], json!([]));
    let mut request = args.clone();
    request["method"] = json!("textDocument/definition");
    request["position"] = json!({"line":2,"character":28});
    let definition = studio.call("language.request", request).await.unwrap();
    assert_eq!(definition["source_hash"], analysis["source_hash"]);
    assert!(!definition["result"].is_null(), "{definition}");
    let error = studio
        .call(
            "language.request",
            json!({"path":"main.vr","source":"fn main() { let value: Int = true; }"}),
        )
        .await
        .unwrap();
    assert!(error["version"].as_i64().unwrap() > analysis["version"].as_i64().unwrap());
    assert!(
        !error["result"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let restored = studio.call("language.request", args).await.unwrap();
    assert_eq!(restored["source_hash"], analysis["source_hash"]);
    assert!(restored["version"].as_i64().unwrap() > error["version"].as_i64().unwrap());
    assert_eq!(restored["result"]["diagnostics"], json!([]));
    let project = studio.call("project.inspect", json!({})).await.unwrap();
    assert_eq!(
        project["analysis"]["coverage"],
        "open-documents-and-source-dependencies"
    );
    assert_eq!(
        project["analysis"]["documents"][0]["source_hash"],
        restored["source_hash"]
    );
    assert_eq!(
        project["analysis"]["documents"][0]["version"],
        restored["version"]
    );
}

#[tokio::test]
async fn context_requirements_are_projected_from_the_same_ast_and_exact_source_ranges() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let source = "context Logger { fn log(message: Text); }\nfn report(value: Int) using [Logger] { print(value); }";
    let result = studio
        .call(
            "language.request",
            json!({"path":"contexts.vr","source":source}),
        )
        .await
        .unwrap();
    assert_eq!(result["result"]["parsed"], true, "{result}");
    let declarations = result["result"]["declarations"].as_array().unwrap();
    assert_eq!(declarations[0]["kind"], "context");
    assert_eq!(declarations[1]["requirements"][0]["source"], "Logger");
    assert_eq!(
        declarations[1]["requirements"][0]["range"]["start"]["line"],
        1
    );
}

#[tokio::test]
async fn proof_declarations_and_contracts_share_the_compiler_snapshot() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let source = concat!(
        "// Ω🙂 ranges must count UTF-16, not UTF-8 bytes\n",
        "theorem identity(A:Type,x:A):A proof=x;\n",
        "lemma implication(P:Type) requires P ensures P proof by assumption;\n",
        "corollary unchanged(A:Type,x:A):A proof=x;\n",
        "axiom assumed(A:Type) ensures A;\n",
        "fn guarded(x:Bool)->Bool requires x ensures result { x }\n",
        "fn plain(x:Bool)->Bool { x }\n",
    );
    let reply = studio.call("language.request", json!({"path":"proofs.vr","source":source}))
        .await.unwrap();
    let snapshot = &reply["result"];
    assert_eq!(snapshot["parsed"], true, "{reply}");
    assert_eq!(snapshot["source_hash"], reply["source_hash"]);
    let declarations = snapshot["declarations"].as_array().unwrap();
    let kinds: Vec<_> = declarations.iter().map(|item| item["kind"].as_str().unwrap()).collect();
    assert_eq!(kinds, ["theorem", "lemma", "corollary", "axiom", "function", "function"]);
    let source_at = |range: &Value| {
        let start = &range["start"];
        let end = &range["end"];
        assert_eq!(start["line"], end["line"]);
        let line = source.lines().nth(start["line"].as_u64().unwrap() as usize).unwrap();
        let utf16: Vec<_> = line.encode_utf16().collect();
        String::from_utf16(&utf16[start["character"].as_u64().unwrap() as usize..end["character"].as_u64().unwrap() as usize]).unwrap()
    };
    for item in declarations {
        assert_eq!(source_at(&item["selection_range"]), item["name"].as_str().unwrap());
        assert_eq!(item["requirements"], json!([]), "logical clauses are not context dependencies");
        for key in ["preconditions", "postconditions"] {
            for clause in item[key].as_array().unwrap() {
                assert_eq!(source_at(&clause["range"]), clause["source"].as_str().unwrap());
            }
        }
    }
    assert_eq!(declarations[1]["preconditions"][0]["source"], "P");
    assert_eq!(declarations[1]["postconditions"][0]["source"], "P");
    assert_eq!(declarations[4]["preconditions"][0]["source"], "x");
    assert_eq!(declarations[4]["postconditions"][0]["source"], "result");
    assert_eq!(declarations[5]["postconditions"], json!([]));
    let project = studio.call("project.inspect", json!({})).await.unwrap();
    assert_eq!(project["analysis"]["documents"][0]["declarations"], snapshot["declarations"],
        "Studio, agent tools and project architecture must use the same declarations");
}

#[tokio::test]
async fn saved_source_analysis_and_submitted_drafts_share_one_service_without_writes() {
    let root = tempfile::tempdir().unwrap();
    let saved = "fn saved() -> Int { 7 }";
    std::fs::write(root.path().join("saved.vr"), saved).unwrap();
    let studio = studio(root.path());
    let from_disk = studio
        .call("language.request", json!({"path":"saved.vr"}))
        .await
        .unwrap();
    let draft = studio
        .call(
            "language.request",
            json!({"path":"saved.vr","source":"fn draft() -> Int { 9 }"}),
        )
        .await
        .unwrap();
    assert_ne!(from_disk["source_hash"], draft["source_hash"]);
    assert_eq!(
        std::fs::read_to_string(root.path().join("saved.vr")).unwrap(),
        saved
    );
    for path in ["../escape.vr", "/escape.vr", ".hidden.vr"] {
        assert!(
            studio
                .call("language.request", json!({"path":path,"source":saved}))
                .await
                .is_err()
        );
    }
    assert!(
        studio
            .call(
                "language.request",
                json!({"path":"saved.vr","method":"workspace/executeCommand","source":saved})
            )
            .await
            .is_err()
    );
    let tools = verum_workbench::codex::tools();
    assert!(
        tools
            .as_array()
            .unwrap()
            .iter()
            .any(|tool| tool["name"] == "verum_analyze")
    );
    let _: Value = from_disk;
}

#[tokio::test]
async fn project_dependency_edits_reach_the_same_studio_and_agent_snapshot() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("Verum.toml"),
        "[cog]\nname='workspace-demo'\n",
    )
    .unwrap();
    std::fs::create_dir(root.path().join("src")).unwrap();
    let dependency = "public fn answer() -> Int { 42 }";
    std::fs::write(root.path().join("src/dependency.vr"), dependency).unwrap();
    let studio = studio(root.path());
    let args = json!({"path":"src/main.vr","source":"mount workspace_demo.dependency.{answer}; fn main() -> Int { answer() }"});
    let first = studio.call("language.request", args.clone()).await.unwrap();
    assert_eq!(first["result"]["diagnostics"], json!([]), "{first:#}");
    assert_eq!(first["result"]["bindings"][0]["name"], "answer");
    studio
        .call(
            "language.request",
            json!({"path":"src/dependency.vr","source":"public fn answer() -> Bool { true }"}),
        )
        .await
        .unwrap();
    let after = studio.call("language.request", args).await.unwrap();
    assert_eq!(after["version"], first["version"]);
    assert_ne!(
        after["result"]["project_revision"],
        first["result"]["project_revision"]
    );
    assert!(
        !after["result"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let project = studio.call("project.inspect", json!({})).await.unwrap();
    assert_eq!(
        project["analysis"]["project_revision"],
        after["result"]["project_revision"]
    );
    assert_eq!(project["analysis"]["sources"].as_array().unwrap().len(), 2);
    assert_eq!(
        std::fs::read_to_string(root.path().join("src/dependency.vr")).unwrap(),
        dependency
    );
}

#[tokio::test]
async fn project_import_coverage_keeps_the_shared_language_source_receipts() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("dependency.vr"), "public fn answer() -> Int { 42 }").unwrap();
    let invalid = "mount dependency.answer; fn incomplete(";
    std::fs::write(root.path().join("broken.vr"), invalid).unwrap();
    let studio = studio(root.path());
    studio.call("language.request", json!({
        "path":"main.vr", "source":"mount dependency.answer; fn main() -> Int { answer() }",
    })).await.unwrap();
    let before = studio.call("project.inspect", json!({})).await.unwrap();
    let graph = &before["analysis"]["import_topology"];
    assert_eq!(graph["scope"], "indexed-source-mounts");
    assert_eq!(graph["project_revision"], before["analysis"]["project_revision"]);
    assert_eq!(graph["unresolved_mounts"], 0);
    assert_eq!(graph["inspected_modules"], 2);
    let gaps = graph["uninspected_sources"].as_array().unwrap();
    assert_eq!(gaps.len(), 1);
    assert_eq!(gaps[0]["origin"]["module"], "broken");
    assert_eq!(gaps[0]["reason"], "parse_unavailable");

    let overlay = studio.call("language.request", json!({
        "path":"broken.vr", "source":"mount dependency.answer;",
    })).await.unwrap();
    let after = studio.call("project.inspect", json!({})).await.unwrap();
    let graph = &after["analysis"]["import_topology"];
    assert_eq!(graph["project_revision"], overlay["result"]["project_revision"]);
    assert_ne!(graph["project_revision"], before["analysis"]["project_revision"]);
    assert_eq!(graph["uninspected_sources"], json!([]));
    let edge = graph["edges"].as_array().unwrap().iter()
        .find(|edge| edge["importer"] == "broken").unwrap();
    assert_eq!(edge["origin"]["source_hash"], overlay["source_hash"]);
    assert_eq!(edge["origin"]["version"], overlay["version"]);
    assert_eq!(&edge["origin"], after["analysis"]["sources"].as_array().unwrap().iter()
        .find(|source| source["module"] == "broken").unwrap());
    assert_eq!(std::fs::read_to_string(root.path().join("broken.vr")).unwrap(), invalid);
}

#[tokio::test]
async fn project_analysis_keeps_private_types_in_their_declaring_module() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("Verum.toml"), "[cog]\nname='sample'\n").unwrap();
    std::fs::create_dir(root.path().join("src")).unwrap();
    std::fs::write(root.path().join("src/provider.vr"),
        "type Hidden<T> is { public value: T };
         public fn make(x: Int)->Hidden<Int> { Hidden { value: x } }
         public fn open(x: Hidden<Int>)->Int { x.value }
         type Receipt is Issued(Int) | Blank;
         public fn issue(n:Int)->Receipt { Issued(n) }
         public fn number(x:Receipt)->Int { match x { Issued(n)=>n, Blank=>0 } }",
    ).unwrap();
    let studio = studio(root.path());
    for (source, issue) in [
        ("mount sample.provider.{make, open}; fn main()->Int { open(make(7)) }", None),
        ("mount sample.provider.make; fn leak(x: Hidden<Int>)->Int { x.value }", Some("Hidden")),
        ("mount sample.provider.Hidden; fn main() {}", Some("Hidden")),
        ("mount sample.provider.{issue, number}; fn main()->Int { number(issue(7)) }", None),
        ("mount sample.provider.issue; fn main()->Int { match issue(7) { Issued(n)=>n, _=>0 } }", Some("Issued")),
        ("mount sample.provider.number; fn main()->Int { number(Blank) }", Some("Blank")),
        ("type Hidden is { public value: Bool }; fn read(x: Hidden)->Bool { x.value }", None),
    ] {
        let reply = studio.call("language.request", json!({
            "path": "src/main.vr", "source": source,
        })).await.unwrap();
        assert_eq!(reply["result"]["parsed"], true, "{reply}");
        let diagnostics = reply["result"]["diagnostics"].as_array().unwrap();
        if let Some(issue) = issue {
            assert!(diagnostics.iter().any(|d| d["message"].as_str().is_some_and(|m| m.contains(issue))),
                "{source}\n{reply}");
        } else {
            assert!(diagnostics.is_empty(), "{source}\n{reply}");
        }
    }
}

#[tokio::test]
async fn architecture_uses_checked_record_dependencies_for_the_current_buffer() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    for (argument, dependencies) in [
        ("carrier", json!([0])),
        ("Int", json!([])),
        ("Missing", Value::Null),
    ] {
        let source = format!(
            "public type Witness<A> is {{ public value: A }};\n\
             public type Pack is {{ public carrier: Type, public witness: Witness<{argument}> }};"
        );
        let snapshot = studio.call("language.request", json!({
            "path": "records.vr", "source": source,
        })).await.unwrap();
        let record = snapshot["result"]["declarations"].as_array().unwrap().iter()
            .find(|item| item["name"] == "Pack").unwrap();
        let fields = record["record_fields"].as_array().unwrap();
        assert_eq!(fields.len(), 2);
        assert_eq!(fields[0]["name"], "carrier");
        assert_eq!(fields[1]["annotation"]["source"], format!("Witness<{argument}>"));
        assert_eq!(fields[1]["depends_on"], dependencies, "{snapshot}");
        let start = &fields[0]["selection_range"]["start"];
        assert_eq!(start["line"], 1);
        assert_eq!(start["character"], source.lines().nth(1).unwrap().find("carrier").unwrap());
        let diagnostics = snapshot["result"]["diagnostics"].as_array().unwrap();
        assert_eq!(diagnostics.iter().any(|d| d["severity"] == 1), dependencies.is_null());
    }
}

#[tokio::test]
async fn receiver_diagnostic_links_to_the_projection_in_the_current_buffer() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let declarations = "public type Witness<A> is { public value: A };\n\
        public type Pack is { public carrier: Type, public witness: Witness<carrier> };\n";
    for padding in ["/* α */ ", "/* 🧮 long */ "] {
        let projection_line = format!("    {padding}let w = x.witness;");
        let source = format!("{declarations}fn stale(x: Pack, y: Pack) -> Pack {{\n{projection_line}\n    x = y;\n    Pack {{ carrier: x.carrier, witness: w }}\n}}");
        let response = studio.call("language.request", json!({"path":"records.vr", "source":source})).await.unwrap();
        let result = &response["result"];
        let diagnostic = result["diagnostics"].as_array().unwrap().iter()
            .find(|d| d["message"].as_str().is_some_and(|m| m.contains("cannot mutate a receiver")))
            .unwrap_or_else(|| panic!("missing mutation diagnostic: {result}"));
        assert_eq!(diagnostic["range"]["start"], json!({"line":4, "character":4}));
        let related = diagnostic["relatedInformation"].as_array().unwrap();
        assert_eq!(related.len(), 1);
        assert_eq!(related[0]["location"]["uri"], result["uri"]);
        let start = projection_line.split_once("x.witness").unwrap().0.encode_utf16().count();
        assert_eq!(related[0]["location"]["range"], json!({
            "start":{"line":3, "character":start},
            "end":{"line":3, "character":start + "x.witness".len()},
        }));
    }
    let valid = format!("{declarations}fn keep(x: &Pack) -> Pack {{ Pack {{ carrier: x.carrier, witness: x.witness }} }}");
    let fixed = studio.call("language.request", json!({"path":"records.vr", "source":valid})).await.unwrap();
    assert!(fixed["result"]["diagnostics"].as_array().unwrap().iter().all(|d| d["severity"] != 1), "{fixed}");
}

#[tokio::test]
async fn impl_block_methods_are_indexed_in_document_snapshot_and_evidence() {
    let root = tempfile::tempdir().unwrap();
    let source = concat!(
        "context Logger { fn log(msg: Text); }\n",
        "type Counter is { value: Int };\n",
        "implement Counter {\n",
        "    fn increment(&mut self, by: Int) -> Int using [Logger]\n",
        "        requires by > 0\n",
        "        ensures result >= by\n",
        "    {\n",
        "        self.value + by\n",
        "    }\n",
        "}\n",
    );
    std::fs::write(root.path().join("counter.vr"), source).unwrap();
    let studio = studio(root.path());
    let reply = studio
        .call("language.request", json!({"path":"counter.vr", "source":source}))
        .await
        .unwrap();
    let snapshot = &reply["result"];
    assert_eq!(snapshot["parsed"], true, "{reply}");
    let declarations = snapshot["declarations"].as_array().unwrap();
    let method = declarations
        .iter()
        .find(|d| d["name"] == "Counter.increment")
        .unwrap_or_else(|| panic!("expected Counter.increment in declarations: {snapshot:#}"));
    assert_eq!(method["kind"], "method");
    assert_eq!(method["requirements"][0]["source"], "Logger");
    assert_eq!(method["preconditions"][0]["source"], "by > 0");
    assert_eq!(method["postconditions"][0]["source"], "result >= by");
    let line3 = source.lines().nth(3).unwrap();
    let inc_col = line3.find("increment").unwrap();
    assert_eq!(method["selection_range"]["start"], json!({"line": 3, "character": inc_col}));

    // Verify `evidence.packet` accepts the `declaration_id` of an impl method too.
    let packet = studio
        .call(
            "evidence.packet",
            json!({
                "path": "counter.vr",
                "expected_source_hash": reply["source_hash"],
                "expected_project_revision": snapshot["project_revision"],
                "declaration_id": method["id"],
            }),
        )
        .await
        .unwrap();
    assert_eq!(packet["analysis"]["declaration"]["name"], "Counter.increment");
    assert_eq!(packet["analysis"]["declaration"]["kind"], "method");
}

#[tokio::test]
async fn studio_language_request_supports_navigation_refactoring_and_signature_help() {
    let root = tempfile::tempdir().unwrap();
    let studio = studio(root.path());
    let source = concat!(
        "type Point is { x: Int, y: Int };\n",
        "implement Point {\n",
        "    fn scale(&self, factor: Int) -> Int { self.x * factor }\n",
        "}\n",
        "fn add(left: Int, right: Int) -> Int { left + right }\n",
        "fn main() -> Int {\n",
        "    let sum = add(1, 2);\n",
        "    add(sum, 3)\n",
        "}\n",
    );

    // 1. textDocument/documentSymbol
    let symbols = studio
        .call(
            "language.request",
            json!({"path":"nav.vr", "source":source, "method":"textDocument/documentSymbol"}),
        )
        .await
        .unwrap();
    let sym_list = symbols["result"].as_array().expect("documentSymbol array");
    assert!(sym_list.iter().any(|s| s["name"] == "add"), "{symbols}");
    assert!(sym_list.iter().any(|s| s["name"] == "Point.scale"), "{symbols}");

    // 2. textDocument/signatureHelp inside `add(1, 2)` on second arg
    let line6 = source.lines().nth(6).unwrap();
    let second_arg_col = line6.find("2)").unwrap();
    let sig_help = studio
        .call(
            "language.request",
            json!({
                "path":"nav.vr", "source":source,
                "method":"textDocument/signatureHelp",
                "position":{"line":6,"character":second_arg_col}
            }),
        )
        .await
        .unwrap();
    assert_eq!(sig_help["result"]["activeParameter"], 1, "{sig_help}");
    assert!(
        sig_help["result"]["signatures"][0]["label"]
            .as_str()
            .is_some_and(|l| l.contains("add") && l.contains("right: Int")),
        "{sig_help}"
    );

    // 3. textDocument/references on `add`
    let refs = studio
        .call(
            "language.request",
            json!({
                "path":"nav.vr", "source":source,
                "method":"textDocument/references",
                "position":{"line":4,"character":4},
                "includeDeclaration": true
            }),
        )
        .await
        .unwrap();
    let ref_locs = refs["result"].as_array().expect("references array");
    assert!(ref_locs.len() >= 2, "expected declaration + call sites: {refs}");

    // 4. textDocument/rename returns read-only WorkspaceEdit without writing disk
    let rename = studio
        .call(
            "language.request",
            json!({
                "path":"nav.vr", "source":source,
                "method":"textDocument/rename",
                "position":{"line":4,"character":4},
                "newName":"sum_pair"
            }),
        )
        .await
        .unwrap();
    assert!(rename["result"]["changes"].is_object(), "{rename}");
    assert!(!root.path().join("nav.vr").exists(), "rename must not write files");

    // Reject invalid identifier on rename
    assert!(
        studio
            .call(
                "language.request",
                json!({
                    "path":"nav.vr", "source":source,
                    "method":"textDocument/rename",
                    "position":{"line":4,"character":4},
                    "newName":"123invalid"
                }),
            )
            .await
            .is_err()
    );

    // 5. textDocument/codeAction returns edits for valid range and rejects out-of-bounds range
    let actions = studio
        .call(
            "language.request",
            json!({
                "path":"nav.vr", "source":source,
                "method":"textDocument/codeAction",
                "range":{"start":{"line":4,"character":0},"end":{"line":4,"character":10}},
                "diagnostics":[]
            }),
        )
        .await
        .unwrap();
    assert!(actions["result"].is_array(), "{actions}");
    assert!(
        studio
            .call(
                "language.request",
                json!({
                    "path":"nav.vr", "source":source,
                    "method":"textDocument/codeAction",
                    "range":{"start":{"line":99,"character":0},"end":{"line":99,"character":1}}
                }),
            )
            .await
            .is_err()
    );
}
