#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn compare_preserves_multiplicity_status_and_pragma_values() {
    let image = source::module_from_units(
        concat!(
            include_str!("fixtures/joined_task.symbols"),
            "\n",
            include_str!("fixtures/text_mutation.symbols")
        ),
        "mod.vr",
        r#"
        mount core.database.sqlite.native.export.value.EvInteger;
        mount core.database.sqlite.native.differential.result.{run_result, RsOk, RsError, pragma_state, side_effect, result_row};
        mount core.database.sqlite.native.differential.case.{CmSideEffect, CmErrorClass, CmRowsetEquivalent, CmExactRows};
        mount core.database.sqlite.native.differential.compare.{compare,is_match,DoSideEffectMismatch};
        fn compare_snapshots() -> Int {
            let a = run_result("a", RsOk).with_effects(side_effect(2_i64, 3_i64, [pragma_state("journal_mode", "wal"), pragma_state("foreign_keys","on")]));
            let b = run_result("b", RsOk).with_effects(side_effect(2_i64, 3_i64, [pragma_state("foreign_keys","on"), pragma_state("journal_mode","wal")]));
            let c = run_result("c", RsOk).with_effects(side_effect(2_i64, 3_i64, [pragma_state("journal_mode","wal"), pragma_state("foreign_keys","off")]));
            let duplicate = run_result("d", RsOk).with_effects(side_effect(2_i64, 3_i64, [pragma_state("journal_mode","wal"), pragma_state("journal_mode","wal")]));
            assert(is_match(&compare(&a,&b,&CmSideEffect)));
            match compare(&a,&c,&CmSideEffect) { DoSideEffectMismatch(field) => assert(field == "pragma_value"), _ => panic("different value accepted") }
            assert(!is_match(&compare(&a,&duplicate,&CmSideEffect)));
            assert(!is_match(&compare(&a,&b,&CmErrorClass(""))));
            let e = run_result("error", RsError("constraint"));
            assert(is_match(&compare(&e, &e, &CmErrorClass("constraint"))));
            let left = run_result("left", RsOk).with_rows([result_row([EvInteger(7_i64)]), result_row([EvInteger(7_i64)])]);
            let right = run_result("right", RsOk).with_rows([result_row([EvInteger(7_i64)]), result_row([EvInteger(9_i64)])]);
            assert(!is_match(&compare(&left, &right, &CmRowsetEquivalent)));
            assert(is_match(&compare(&left, &left, &CmExactRows)));
            37
        }
    "#,
        &[
            ("collections/mod.vr", "mount:List"),
            ("collections/list.vr", "List<T>.with_capacity"),
            (
                "text/text.vr",
                "Text.from Clone@Text.clone Text.from_int Text.push_int",
            ),
            ("intrinsics/runtime/text.vr", "text_copy"),
            ("database/sqlite/native/differential/result.vr", "*"),
            ("database/sqlite/native/differential/compare.vr", "*"),
            ("database/sqlite/native/differential/case.vr", "CaseMode"),
            (
                "database/sqlite/native/export/value.vr",
                "ExportValue render_sql_literal quote_sql_text render_blob_x hex_digit render_float",
            ),
        ],
    );
    source::check_both_images(image, "core.compare_snapshots", 37);
}
