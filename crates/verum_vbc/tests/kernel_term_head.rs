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

#[test]
fn lookup_borrows_the_innermost_binding_and_preserves_the_context() {
    let model = "verify/kernel_soundness/model.vr";
    let image = source::module_with_units(model, r#"
        mount core.verify.kernel_soundness.judgment.{Context, context_lookup, context_length};
        fn level_of(ctx: &Context, name: &Text) -> Int {
            match context_lookup(ctx, name) {
                Maybe.Some(term) => match core_term_head(term) {
                    CoreType.UniverseTy { level } => universe_concrete_level(level).unwrap(),
                    _ => panic("expected a universe"),
                },
                Maybe.None => -1,
            }
        }
        fn query_bindings() -> Int {
            let mut ctx = Context.new();
            assert(context_length(&ctx) == 0);
            assert(level_of(&ctx, &"x") == -1);
            ctx.bind("x", CoreTerm.Universe { level: UniverseLevel.Concrete { level: 7 } });
            ctx.bind("y", CoreTerm.Universe { level: UniverseLevel.Concrete { level: 11 } });
            ctx.bind("x", CoreTerm.Universe { level: UniverseLevel.Concrete { level: 37 } });
            assert(context_length(&ctx) == 3);
            assert(level_of(&ctx, &"missing") == -1);
            assert(level_of(&ctx, &"y") == 11);
            level_of(&ctx, &"x")
        }
    "#, &[
        (model, "CoreTerm CoreType UniverseLevel FrameworkId SmtCertificateRef core_term_head universe_concrete_level"),
        ("verify/kernel_soundness/judgment.vr", "Binding Context Context.new Context.bind context_lookup context_length"),
    ]);
    source::check_both_images(image, "core.verify.kernel_soundness.model.query_bindings", 37);
}
