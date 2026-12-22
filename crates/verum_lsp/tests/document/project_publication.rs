use super::*;
use crate::AnalysisControl;

const SOURCE: &str = "fn answer() -> Int { 42 }";

fn input(file_id: FileId, module: &Module) -> ProjectInput<'_> {
    ProjectInput {
        file_id,
        version: 1,
        source_mode: Default::default(),
        text: SOURCE.into(),
        parsed: Some(module),
    }
}

#[test]
fn project_draft_allows_readers_and_keeps_the_last_complete_result_on_cancellation() {
    let store = DocumentStore::new();
    let uri = Url::parse("file:///answer.vr").unwrap();
    let file_id =
        store.open_with_source_mode_deferred(uri.clone(), SOURCE.into(), 1, Default::default());
    let parsed = store.get_module(&uri).unwrap();
    let original = store
        .with_document(&uri, |doc| {
            (
                doc.text.as_ptr(),
                doc.module.as_ref().unwrap().items.as_slice().as_ptr(),
                doc.last_parse_us,
            )
        })
        .unwrap();

    for cancel in [false, true] {
        let control = AnalysisControl::default();
        let result =
            store.analyse_project_document(&uri, input(file_id, &parsed), &control, |draft| {
                // This exact point used to be inside the document write guard.
                // Use try_read so a regression fails rather than hanging the test.
                let entry = store.get_document(&uri).unwrap();
                let live = entry
                    .try_read()
                    .expect("text must remain readable during checking");
                assert_eq!(live.text, SOURCE);
                assert_eq!(
                    live.analysis_revision.as_deref(),
                    cancel.then_some("complete")
                );
                drop(live);
                drop(entry);
                assert!(draft.module.is_none());
                assert!(draft.get_symbol("answer").is_some());
                let mut checker = TypeChecker::new();
                checker.register_builtins();
                checker.set_analysis_control(control.clone());
                draft.check_project(&mut checker, &parsed, "complete".into())?;
                if cancel {
                    draft.analysis_revision = Some("discarded".into());
                    draft.symbols.clear();
                    control.cancel();
                }
                Ok(())
            });
        if cancel {
            assert!(matches!(
                result,
                Err(verum_types::TypeError::AnalysisCancelled)
            ));
        } else {
            result.unwrap();
        }
        store
            .with_document(&uri, |doc| {
                assert_eq!(doc.analysis_revision.as_deref(), Some("complete"));
                assert_eq!(doc.project_check_count, 1);
                assert!(doc.get_symbol("answer").is_some());
                assert_eq!(doc.text.as_ptr(), original.0);
                assert_eq!(
                    doc.module.as_ref().unwrap().items.as_slice().as_ptr(),
                    original.1
                );
                assert_eq!(doc.last_parse_us, original.2);
            })
            .unwrap();
    }
}

#[test]
fn project_draft_cannot_replace_an_edit_or_a_reopened_buffer_at_the_same_version() {
    for reopen in [false, true] {
        let store = DocumentStore::new();
        let uri = Url::parse("file:///answer.vr").unwrap();
        let original =
            store.open_with_source_mode_deferred(uri.clone(), SOURCE.into(), 1, Default::default());
        let parsed = store.get_module(&uri).unwrap();
        let replacement = "fn latest() -> Int { 2 }";
        let result = store.analyse_project_document(
            &uri,
            input(original, &parsed),
            &AnalysisControl::default(),
            |draft| {
                draft.analysis_revision = Some("obsolete".into());
                if reopen {
                    store.close(&uri);
                    store.open_with_source_mode_deferred(
                        uri.clone(),
                        replacement.into(),
                        1,
                        Default::default(),
                    );
                } else {
                    store.try_update(&uri, replacement.into(), 2).unwrap();
                }
                Ok(())
            },
        );
        assert!(matches!(
            result,
            Err(verum_types::TypeError::AnalysisCancelled)
        ));
        store
            .with_document(&uri, |doc| {
                assert_eq!(doc.file_id != original, reopen);
                assert_eq!(doc.version, if reopen { 1 } else { 2 });
                assert_eq!(doc.text, replacement);
                assert!(doc.get_symbol("latest").is_some());
                assert!(doc.analysis_revision.is_none());
                assert_eq!(doc.project_check_count, 0);
            })
            .unwrap();
    }
}
