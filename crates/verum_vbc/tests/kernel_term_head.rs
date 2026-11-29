#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn structural_heads_borrow_the_payload_of_the_observed_term() {
    let path = "verify/kernel_soundness/model.vr";
    let declarations = "CoreTerm CoreType UniverseLevel FrameworkId SmtCertificateRef core_term_head universe_is_prop universe_concrete_level";
    let image = source::module_with_units(path, r#"
        fn observe_term() -> Int {
            let term = CoreTerm.Universe { level: UniverseLevel.Concrete { level: 37 } };
            let named_term = CoreTerm.Inductive { path: "Nat", args: List.new() };
            match core_term_head(&named_term) {
                CoreType.InductiveTy { path } => assert(*path == "Nat"),
                _ => panic("expected an inductive head"),
            }
            assert(universe_is_prop(&UniverseLevel.Prop));
            match core_term_head(&term) {
                CoreType.UniverseTy { level } => {
                    assert(!universe_is_prop(level));
                    universe_concrete_level(level).unwrap()
                },
                _ => panic("expected a universe head"),
            }
        }
    "#, &[(path, declarations)]);
    source::check_both_images(image, "core.verify.kernel_soundness.model.observe_term", 37);
}
