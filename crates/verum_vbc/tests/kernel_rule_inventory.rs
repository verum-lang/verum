#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn inventory_partitions_every_rule_and_retains_the_reasons_for_refusal() {
    let owner = "verify/kernel_soundness/theorem.vr";
    let image = source::module_with_units(
        owner,
        r#"
        mount core.verify.kernel_soundness.judgment.KERNEL_RULE_COUNT;
        fn inspect_inventory() -> Int {
            let rows = corpus_rows();
            let refusals = unsupported_lemma_list();
            let admissions = admitted_lemma_iou_list();
            assert(rows.len() == KERNEL_RULE_COUNT);
            assert(!corpus_has_only_structural_lemmas());
            assert(refusals.len() == unsupported_rule_count());
            assert(admissions.len() == admitted_rule_count());
            assert(refusals[0].first == "K_HComp");
            assert(refusals[0].second == "The executable kernel refuses composition until partial-element support and boundary coherence are checked");
            proved_rule_count() + refusals.len() + admissions.len() +
                unverified_framework_rule_count() + model_unavailable_rule_count()
        }
    "#,
        &[
            (owner, "*"),
            (
                "verify/kernel_soundness/judgment.vr",
                "KernelRule kernel_rule_name KERNEL_RULE_COUNT",
            ),
            (
                "verify/kernel_soundness/theorems.vr",
                "LemmaStatus lemma_status lemma_name",
            ),
            (
                "base/maybe.vr",
                "MaybeIter Iterator@MaybeIter<T>.next IntoIterator@Maybe<T>.into_iter",
            ),
            ("text/text.vr", "Text.from Clone@Text.clone"),
            ("intrinsics/runtime/text.vr", "text_copy"),
        ],
    );
    source::check_both_images(
        image,
        "core.verify.kernel_soundness.theorem.inspect_inventory",
        38,
    );
}
