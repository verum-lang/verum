//! Exercise the pipeline's real meta contexts with a private PATH and cwd.
use super::CompilationPipeline;
use crate::meta::{MetaContext, MetaError, MetaExpr, ProjectInfoData, builtins::RequiredContext};
use crate::{CompilerOptions, CoreConfig, Session};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use verum_ast::MetaValue;
use verum_common::List;

#[path = "../support/test_process.rs"]
mod test_process;

fn query(ctx: &mut MetaContext, name: &str) -> MetaValue {
    ctx.eval_meta_expr(&MetaExpr::Call(name.into(), List::new()))
        .unwrap()
}

fn contexts(core: bool) -> (MetaContext, MetaContext) {
    let mut session = Session::new(CompilerOptions {
        input: "source/main.vr".into(),
        ..CompilerOptions::default()
    });
    let pipeline = if core {
        CompilationPipeline::new_core(&mut session, CoreConfig::new("source"))
    } else {
        CompilationPipeline::new_interpreter(&mut session)
    };
    let make = || {
        let mut ctx = pipeline.fresh_meta_ctx_with_version_stamp();
        ctx.enabled_contexts.enable(RequiredContext::ProjectInfo);
        ctx
    };
    (make(), make())
}

#[test]
fn metadata_queries_share_one_revision_per_pipeline_only_on_demand() {
    const CHILD: &str = "VERUM_TEST_LAZY_STAMP";
    if std::env::var_os(CHILD).is_none() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path().canonicalize().unwrap();
        fs::create_dir(root.join("source")).unwrap();
        fs::create_dir_all(root.join("other/source")).unwrap();
        let git = root.join("git");
        fs::write(
            &git,
            r#"#!/bin/sh
printf '%s\n' "$*" >> "$VERUM_TEST_LAZY_STAMP/calls"
[ "$*" = "rev-parse HEAD" ] && [ -f revision ] || exit 128
read -r revision < revision || exit 128
printf '%s\n' "$revision"
"#,
        )
        .unwrap();
        fs::set_permissions(git, fs::Permissions::from_mode(0o755)).unwrap();
        let result =
            test_process::command!(metadata_queries_share_one_revision_per_pipeline_only_on_demand)
                .current_dir(&root)
                .env(CHILD, &root)
                .env("PATH", &root)
                .output()
                .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert!(String::from_utf8_lossy(&result.stdout).contains("STAMP_CHECKED"));
        return;
    }

    let root = std::env::current_dir().unwrap();
    assert_eq!(
        root.as_os_str(),
        std::env::var_os(CHILD).unwrap().as_os_str()
    );
    let log = root.join("calls");
    let head = root.join("source/revision");
    let (mut first, mut sibling) = contexts(false);
    let (mut bootstrap, mut worker) = contexts(true);
    let time = query(&mut first, "project_build_time_ms");
    assert!(matches!(time, MetaValue::UInt(t) if t > 0));
    let mut disabled = first.clone();
    disabled.enabled_contexts = Default::default();
    assert!(matches!(
        disabled.eval_meta_expr(&MetaExpr::Call("project_git_revision".into(), List::new())),
        Err(MetaError::MissingContext { .. })
    ));
    assert!(matches!(
        first.eval_meta_expr(&MetaExpr::Call(
            "version_stamp".into(),
            [MetaExpr::Literal(MetaValue::Int(1))].into_iter().collect(),
        )),
        Err(MetaError::ArityMismatch { .. })
    ));
    for revision in [Some("specified".into()), None] {
        let mut explicit = first
            .clone()
            .with_project_info(ProjectInfoData::new().with_git_revision(revision.clone()));
        assert_eq!(
            query(&mut explicit, "project_git_revision"),
            MetaValue::Text(revision.unwrap_or_default())
        );
    }
    assert!(!log.exists());

    fs::write(&head, "original\n").unwrap();
    // A relative input must keep its original parent, even when the
    // compiler host later changes working directory.
    std::env::set_current_dir(root.join("other")).unwrap();
    assert_eq!(
        query(&mut first, "project_git_revision"),
        MetaValue::Text("original".into())
    );
    fs::remove_file(&head).unwrap();
    let MetaValue::Tuple(stamp) = query(&mut sibling, "version_stamp") else {
        panic!("expected a version stamp");
    };
    assert_eq!(stamp[1], MetaValue::Text("original".into()));
    assert_eq!(stamp[2], time);
    assert_eq!(fs::read_to_string(&log).unwrap(), "rev-parse HEAD\n");

    // Failure is also captured once and does not poison the next build.
    let MetaValue::Tuple(missing) = query(&mut bootstrap, "version_stamp") else {
        panic!("expected an unavailable revision");
    };
    assert_eq!(missing[1], MetaValue::Text("".into()));
    fs::write(&head, "updated\n").unwrap();
    assert_eq!(query(&mut worker, "project_git_revision"), missing[1]);
    std::env::set_current_dir(&root).unwrap();
    let (mut fresh, _) = contexts(false);
    assert_eq!(
        query(&mut fresh, "project_git_revision"),
        MetaValue::Text("updated".into())
    );
    fs::remove_file(root.join("git")).unwrap();
    let (mut no_git, _) = contexts(false);
    assert_eq!(query(&mut no_git, "project_git_revision"), missing[1]);
    assert_eq!(
        fs::read_to_string(log).unwrap(),
        "rev-parse HEAD\n".repeat(3)
    );
    println!("STAMP_CHECKED");
}
