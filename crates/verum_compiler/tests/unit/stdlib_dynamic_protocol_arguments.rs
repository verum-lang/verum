use super::*;

#[test]
fn release_generic_dynamic_protocol_declarations() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let module = registry.read().get_by_path("core.net.proxy.rate_limit").unwrap().ast.clone();
    check_source_module(&mut phase.configured_checker(), "core.net.proxy.rate_limit", &module, &registry)
        .unwrap_or_else(|errors| panic!("rate limiter: {errors:?}"));

    let source = "module dynamic_client; mount core.math.graph.{Graph, GraphPresheaf, FreeGraphCategory};
        fn inspect<V,L,S>(p:&dyn GraphPresheaf<V,L,S>)->Heap<dyn Graph<V,L>> {p.graph()}
        fn underlying<V,L,P:FreeGraphCategory<V,L>>(p:&P)->Heap<dyn Graph<V,L>> {p.underlying()}";
    let module = Parser::new(source).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "dynamic_client", &module, &registry)
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"));

    // Other declarations in this complete provider have independent domain
    // errors. Inspect the actual interfaces the release checker published.
    let owner = "core.math.infinity_topos";
    let module = registry.read().get_by_path(owner).unwrap().ast.clone();
    let mut checker = phase.configured_checker();
    let admission = check_source_module(&mut checker, owner, &module, &registry);
    let protocols = checker.protocol_checker.read();
    let topology = protocols.get_protocol_definition("core.math.infinity_topos.GrothendieckTopology")
        .unwrap_or_else(|| panic!("topology declaration missing: {admission:?}"));
    let verum_types::protocol::ProtocolConstraints::Declared { parameters, .. } = &topology.constraints else {
        panic!("missing topology telescope");
    };
    let [verum_types::context::GenericBinder::Type(category)] = parameters.as_slice() else { panic!("category binder"); };
    let method = &topology.methods[&"is_covering".into()];
    let verum_types::Type::Function { params, .. } = &method.ty else { panic!("is_covering signature"); };
    let Some(verum_types::Type::Reference { inner, .. }) = params.last() else { panic!("borrowed sieve"); };
    let verum_types::Type::DynProtocol { bounds } = inner.as_ref() else { panic!("dynamic sieve"); };
    let [sieve] = bounds.as_slice() else { panic!("single sieve application"); };
    assert_eq!(sieve.protocol, verum_types::protocol::ProtocolBound::object("core.math.infinity_topos.Sieve").protocol);
    assert_eq!(sieve.args.as_slice(), &[verum_types::Type::Var(*category)]);

    let Some(verum_types::Type::Record(fields)) = checker.resolved_type("__struct_fields_core.math.infinity_topos.Site") else {
        panic!("registered Site fields missing: {admission:?}");
    };
    // The sieve is dynamic, but the site owns an independent topology carrier.
    let site_category = &fields[&Text::from("underlying_category")];
    let site_topology = &fields[&Text::from("topology")];
    assert_ne!(site_category, site_topology);
    assert!(!matches!(site_topology, verum_types::Type::DynProtocol { .. }));

    // Check the actual public projections, independently of the internal
    // representation used for variables in a stored record declaration.
    let client = "module site_client;
        mount core.math.infinity_category.InfinityCategory;
        mount core.math.infinity_topos.{Site, GrothendieckTopology};
        fn category<C:InfinityCategory,J:GrothendieckTopology<C>>(s:&Site<C,J>)->&C { s.category() }
        fn topology<C:InfinityCategory,J:GrothendieckTopology<C>>(s:&Site<C,J>)->&J { s.topology() }";
    let check = |text: &str| {
        let module = Parser::new(text).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "site_client", &module, &registry)
    };
    check(client).expect("the two projections preserve the supplied carriers");
    let wrong = client.replace("->&J { s.topology()", "->&C { s.topology()");
    let errors = check(&wrong).expect_err("a topology is not its category");
    assert!(errors.iter().any(|e| e.message().to_ascii_lowercase().contains("mismatch")), "{errors:?}");
}

#[test]
fn presheaf_restriction_uses_the_given_arrow_and_presheaf() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for (body, accepted) in [
        ("p.restrict(f, s)", true),
        ("q.restrict(f, s)", false),
        ("p.restrict(g, s)", false),
        ("s", false),
    ] {
        let source = format!("module presheaf_client;
            mount core.math.infinity_category.InfinityCategory;
            mount core.math.infinity_topos.{{InfPresheaf, SheafInfinityTopos, Site, construct_sheaf_topos}};
            fn from_site<C:InfinityCategory,X:SheafInfinityTopos<C>>(site:Site<C,X.Topology>)->X {{
                construct_sheaf_topos<C,X>(site)
            }}
            fn pull<C:InfinityCategory,F:InfPresheaf<C>>(p:&F, q:&F, f:C.Arrow, g:C.Arrow,
                s:p.sections(C.target(f))) -> p.sections(C.source(f)) {{ {body} }}");
        let module = Parser::new(&source).parse_module().unwrap();
        let result = check_source_module(&mut phase.configured_checker(), "presheaf_client", &module, &registry);
        if accepted {
            result.unwrap_or_else(|errors| panic!("{body}: {errors:?}"));
            // The supplied site must carry this model's topology, even when
            // both candidates are topologies on the same category.
            let wrong = source
                .replace("X:SheafInfinityTopos<C>>", "X:SheafInfinityTopos<C>,Y:SheafInfinityTopos<C>>")
                .replace("site:Site<C,X.Topology>", "site:Site<C,Y.Topology>");
            let other = Parser::new(&wrong).parse_module().unwrap();
            let errors = check_source_module(&mut phase.configured_checker(), "presheaf_client", &other, &registry)
                .expect_err("an unrelated topology must not inhabit X.Topology");
            assert!(errors.iter().any(|e| e.message().to_ascii_lowercase().contains("mismatch")), "{errors:?}");
        } else {
            let errors = result.expect_err(body);
            assert!(errors.iter().any(|error| error.message().to_ascii_lowercase().contains("mismatch")), "{body}: {errors:?}");
        }
    }
}
