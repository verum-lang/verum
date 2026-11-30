use super::*;
use crate::phases::semantic_analysis::SemanticAnalysisPhase;

#[test]
fn a_synchronous_callback_selects_length_and_element_clone_on_a_byte_slice() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let owner = "slice_callback";
    let source = "module slice_callback; mount core.base.protocols.Clone;
        fn last<T:Clone>(values:&[T])->T { values[values.len() - 1].clone() }
        fn take_last(values:&[Byte])->Byte {
            let select:fn(&[Byte])->Byte = |xs| last(xs);
            select(values)
        }";
    let file = session.load_source_string(source, "slice_callback.vr".into()).unwrap();
    let ast = verum_fast_parser::FastParser::new().parse_module_str(source, file).unwrap();
    let selected = prepare_source_roster(&[(owner, owner, &ast)], &TargetConfig::host(), true).unwrap();
    let module = &selected[0].2;
    register_sources(&registry, [(owner, owner, module)]).unwrap();
    check_source_module(&mut phase.configured_checker(), owner, module, &registry)
        .unwrap_or_else(|errors| panic!("{errors:#?}"));
}

#[test]
fn derived_clone_supplies_the_superprotocol_of_release_copy_types() {
    check_release_owners(&[
        "core.action.primitives",
        "core.action.effects",
        "core.theory_interop.congruence_closure",
    ]);
}

#[test]
fn recursive_clone_requires_an_owned_component_with_a_uniform_witness() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for (owner, declaration, accepted) in [
        (
            "clone_tree",
            "@derive(Clone) type Tree is Leaf(Int) | Branch(List<Tree>) | Node(Heap<Tree>);",
            true,
        ),
        (
            "clone_direct_cycle",
            "type Tree is Leaf(Int) | Branch(List<Tree>);
            implement Clone for Tree where type Tree:Clone {
                fn clone(&self)->Tree { Tree.Leaf(0) } }",
            false,
        ),
        (
            "clone_specialized",
            "type Children<T> is { nodes:List<T> };
            implement Clone for Children<Tree> where type Tree:Clone {
                fn clone(&self)->Children<Tree> { Children { nodes: List.new() } } }
            @derive(Clone) type Tree is Leaf(Int) | Branch(Children<Tree>);",
            false,
        ),
    ] {
        let source = format!(
            "module {owner}; mount core.base.protocols.Clone;
            mount core.collections.list.List; mount core.base.memory.Heap; {declaration}
            fn duplicate<T:Clone>(x:&T)->T {{ x.clone() }}
            fn copy_tree(x:&Tree)->Tree {{ duplicate(x) }}"
        );
        let file = session
            .load_source_string(&source, format!("{owner}.vr").into())
            .unwrap();
        let ast = verum_fast_parser::FastParser::new()
            .parse_module_str(&source, file)
            .unwrap();
        let selected =
            prepare_source_roster(&[(owner, owner, &ast)], &TargetConfig::host(), true).unwrap();
        let module = &selected[0].2;
        register_sources(&registry, [(owner, owner, module)]).unwrap();
        let result = check_source_module(&mut phase.configured_checker(), owner, module, &registry);
        if accepted {
            result.unwrap_or_else(|errors| panic!("{owner}: {errors:?}"));
        } else {
            let errors = result.expect_err(owner);
            assert!(
                errors.iter().any(|e| e.code() == Some("E405")
                    && e.message().contains("core::base::protocols::Clone")),
                "{owner}: {errors:?}"
            );
        }
    }
}

#[test]
fn derived_clone_requires_a_witness_for_the_payload() {
    let parser = verum_fast_parser::FastParser::new();
    let protocol = parser.parse_module_str(
        "@no_implicit_prelude module core.base.protocols; public type Clone is protocol { fn clone(&self) -> Self; };",
        FileId::new(0),
    ).unwrap();
    let app = parser
        .parse_module_str(
            "module client; mount core.base.protocols.Clone;
         type Opaque is { n:Int };
         implement Opaque { fn clone(&self) -> Opaque { Opaque { n: 0 } } }
         @derive(Clone) type Wrapper<T> is { value:T };
         fn need<T:Clone>(x:&T)->T { x.clone() }
         fn reject(x:&Wrapper<Opaque>)->Wrapper<Opaque> { need(x) }",
            FileId::new(1),
        )
        .unwrap();
    let selected = prepare_source_roster(
        &[
            ("core.base.protocols", "protocols.vr", &protocol),
            ("client", "client.vr", &app),
        ],
        &TargetConfig::host(),
        true,
    )
    .unwrap();
    let registry =
        source_registry(selected.iter().map(|(o, p, m)| (o.as_str(), p.as_str(), m))).unwrap();
    let errors = check_source_module(
        &mut SemanticAnalysisPhase::new().configured_checker(),
        "client",
        &selected[1].2,
        &registry,
    )
    .expect_err("an inherent clone cannot satisfy the protocol");
    assert!(
        errors
            .iter()
            .any(|e| e.code() == Some("E405") && e.message().contains("Opaque")),
        "{errors:?}"
    );
}

#[test]
fn derived_clone_reconstructs_selected_tags_and_calls_the_payload_witness() {
    crate::derives::clone_registry_tests::run_payloads(false);
}

#[test]
fn clone_copy_field_requires_value_copy_permission() {
    let declarations = "@no_implicit_prelude module core.base.protocols;
        public type Clone is protocol { fn clone(&self)->Self; };
        public type Copy is protocol extends Clone {};
        type Owned is { n:Int }; implement Clone for Owned { fn clone(&self)->Self { Owned{n:self.n} } }
        @derive(Clone) type Stored<T> is { @clone(copy) data:T };
        fn duplicate<T:Clone>(v:&T)->T {v.clone()}";
    for call in ["duplicate(v)", "v.clone()"] {
        let source = format!("{declarations} fn reject(v:&Stored<Owned>)->Stored<Owned> {{ {call} }}");
        let ast = verum_fast_parser::FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let selected = prepare_source_roster(
            &[("core.base.protocols", "protocols.vr", &ast)],
            &TargetConfig::host(),
            true,
        )
        .unwrap();
        let module = &selected[0].2;
        let registry = source_registry([("core.base.protocols", "protocols.vr", module)]).unwrap();
        let errors = check_source_module(
            &mut SemanticAnalysisPhase::new().configured_checker(),
            "core.base.protocols",
            module,
            &registry,
        )
        .expect_err("Owned has Clone but lacks Copy");
        assert!(
            errors.iter().any(|error| error.code() == Some("E405")
                && error.message().contains("Copy")
                && error.message().contains("Owned")),
            "{call}: {errors:?}"
        );
    }
}

#[test]
fn clone_field_policy_rejects_unknown_arguments_and_duplicates() {
    for option in ["@clone", "@clone(shallow)", "@clone(copy) @clone(copy)"] {
        let source = format!("@derive(Clone) type Example is {{ {option} data:Int }};");
        let ast = verum_fast_parser::FastParser::new()
            .parse_module_str(&source, FileId::new(0))
            .unwrap();
        let verum_ast::ItemKind::Type(decl) = &ast.items[0].kind else {
            panic!("expected declared type")
        };
        let failure = crate::derives::DeriveRegistry::new()
            .expand("Clone", decl, decl.span)
            .expect_err("malformed field policy");
        assert!(
            failure.to_string().contains("expected one `@clone(copy)`"),
            "{failure}"
        );
    }
}
