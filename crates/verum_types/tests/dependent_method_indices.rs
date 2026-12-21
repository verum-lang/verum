use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker};

fn register(source: &str) -> Result<TypeChecker, String> {
    let module = Parser::new(source).parse_module().unwrap();
    check_module(&module)
}

fn check_module(module: &verum_ast::Module) -> Result<TypeChecker, String> {
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path("indexed_methods");
    let mut errors: Vec<_> = checker
        .prepare_module_declarations(module)
        .iter()
        .map(|error| format!("{error:?}"))
        .collect();
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}"));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .iter()
            .map(|error| format!("{error:?}")),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|error| error.is_error())
            .map(|error| format!("{error:?}")),
    );
    if !errors.is_empty() {
        return Err(errors.join("\n"));
    }
    Ok(checker)
}

#[test]
fn type_families_use_the_lexical_callable_and_its_actual_arguments() {
    for name in ["T", "t"] {
        let keep = format!(
            "fn keep({name}:pure fn(Int)->Type, i:Int, j:Int, value:{name}(i)) -> {name}(i) {{ value }}"
        );
        register(&keep).unwrap();
        let swapped = keep.replace(&format!("-> {name}(i)"), &format!("-> {name}(j)"));
        let error = register(&swapped).err().expect("different point");
        assert!(error.contains("Mismatch"), "{swapped} {error}");
    }
    for (family, result, accepted) in [("f", "i", true), ("g", "i", false), ("f", "j", false)] {
        let source = format!(
            "type Witness<A> is {{ proof:A }};
             type Family is pure fn(Int)->Type;
             fn keep(f:Family,g:Family,i:Int,j:Int,x:Witness<f(i)>)->Witness<{family}({result})>{{x}}"
        );
        let outcome = register(&source);
        assert_eq!(outcome.is_ok(), accepted, "{source} {:?}", outcome.err());
    }
}

#[test]
fn type_families_open_under_a_call_and_close_over_their_own_binders() {
    let keep = "fn keep(f:pure fn(Int)->Type, i:Int, value:f(i)) -> f(i) { value }";
    for (body, accepted) in [
        ("keep(t, i, value)", true),
        ("keep(t, j, value)", false),
        ("keep(u, i, value)", false),
        ("let result:t(i) = value; result", true),
        ("let result:t(j) = value; result", false),
    ] {
        let source = format!(
            "{keep} fn relay(t:pure fn(Int)->Type, u:pure fn(Int)->Type, i:Int, j:Int, value:t(i))
                -> t(i) {{ {body} }}"
        );
        let outcome = register(&source);
        assert_eq!(outcome.is_ok(), accepted, "{source} {:?}", outcome.err());
    }
    register(
        "fn pass(f:fn(t:pure fn(Int)->Type,i:Int,x:t(i))->t(i))
                -> fn(u:pure fn(Int)->Type,j:Int,y:u(j))->u(j) { f }",
    )
    .unwrap();
}

#[test]
fn type_families_require_pure_stable_well_sorted_applications() {
    for (family, input, indices) in [
        ("fn(Int)->Type", "i:Int", "i"),
        ("async fn(Int)->Type", "i:Int", "i"),
        ("pure fn(Int)->Int", "i:Int", "i"),
        ("pure fn(Int)->Type", "i:Bool", "i"),
        ("pure fn(Int)->Type", "i:Int", "i,i"),
        ("pure fn(Int)->Type", "i:Int", "missing"),
        ("pure fn(Int)->Type", "mut i:Int", "i"),
        ("pure fn(&mut Int)->Type", "i:&mut Int", "i"),
    ] {
        let source = format!("fn reject(f:{family}, {input}, x:f({indices})) {{}}");
        let error = register(&source).err().expect("invalid type family");
        assert!(error.contains("E405"), "{source} {error}");
    }
}

#[test]
fn quotient_requires_evidence_from_the_declared_relation_in_order() {
    let mut declarations = Parser::new(include_str!("../../../core/math/hott.vr"))
        .parse_module()
        .unwrap();
    declarations.items.retain(|item| matches!(
        &item.kind,
        verum_ast::ItemKind::Type(ty) if matches!(ty.name.as_str(), "HottPath" | "IsSet" | "QuotientRelation" | "Quotient")
    ));
    assert_eq!(declarations.items.len(), 4);

    let check = |source: &str| {
        let mut module = declarations.clone();
        module
            .items
            .extend(Parser::new(source).parse_module().unwrap().items);
        check_module(&module)
    };
    for (evidence, accepted) in [
        ("R.at(a,b)", true),
        ("R.at(b,a)", false),
        ("S.at(a,b)", false),
        ("Bool", false),
    ] {
        let client = format!(
            "fn witness<R:QuotientRelation<Int>, S:QuotientRelation<Int>, Q:Quotient<Int,R>>(
                a:Int, b:Int, proof:{evidence}) -> HottPath<Q.Q>(Q.class(a), Q.class(b)) {{
                Q.relate(a,b,proof)
            }}"
        );
        let result = check(&client);
        assert_eq!(result.is_ok(), accepted, "{client}: {:?}", result.err());
    }
    let concrete = "type Evidence is { witness: Type };
        type Relation is ();
        implement QuotientRelation<&Evidence> for Relation {
            pure fn at(a: &Evidence, b: &Evidence) -> Type { a.witness }
        }
        fn select<R: QuotientRelation<&Evidence>>(a: &Evidence, b: &Evidence) -> Type { R.at(a,b) }";
    let result = check(&format!(
        "{concrete} fn admissible(a:&Evidence,b:&Evidence)->Type {{ select<Relation>(a,b) }}"
    ));
    assert!(result.is_ok(), "{:?}", result.err());
    let result = check(&format!(
        "{concrete} fn invalid(a:&Evidence,b:&Evidence)->Type {{ select<Int>(a,b) }}"
    ));
    assert!(result.is_err());
}

#[test]
fn bounded_static_calls_substitute_only_the_selected_methods_value_inputs() {
    let family = "type Family is protocol {
        pure fn at(first:Int, second:Int) -> Type;
        fn value(first:Int, second:Int) -> Self.at(first,second);
    };";
    for (parameters, actuals, output, accepted) in [
        ("a:Int,b:Int", "a,b", "a,b", true),
        ("a:Int,b:Int", "a,b", "b,a", false),
        ("", "11,27", "11,27", true),
        ("", "11,27", "27,11", false),
        ("b:Int", "true,b", "11,b", false),
    ] {
        let source = format!("{family} fn get<C:Family>({parameters}) -> C.at({output}) {{ C.value({actuals}) }}");
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}: {:?}", result.err());
    }
    let unstable = format!("{family} fn opaque(a:Int)->Int {{a}}
        fn get<C:Family>(a:Int,b:Int)->C.at(a,b) {{ C.value(opaque(a),b) }}");
    assert!(register(&unstable).is_err());
}

#[test]
fn checked_telescope_keeps_the_method_object_and_each_index() {
    let checker = register(
        "
        type Fibers is protocol {
            fn law(&self, other: &Self, x: Int, y: Int, a: self.at(x),
                   b: other.at(x), c: self.at(y), d: self.at(1)) -> self.at(x);
            pure fn at(&self, n: Int) -> Type;
        };
    ",
    )
    .unwrap();
    let protocols = checker.protocol_checker.read();
    let protocol = protocols
        .get_protocol_definition("indexed_methods.Fibers")
        .unwrap();
    let Type::Function {
        params,
        return_type,
        ..
    } = &protocol.methods.get(&"law".into()).unwrap().ty
    else {
        panic!("signature")
    };
    assert!(checker.types_equivalent(&params[3], return_type));
    for other in &params.as_slice()[4..] {
        assert!(!checker.types_equivalent(other, return_type));
    }
}

#[test]
fn wrong_result_domain_arity_and_unbound_index_are_rejected() {
    for (declaration, use_site, diagnostic) in [
        (
            "pure fn at(&self, n: Int) -> Bool;",
            "self.at(x)",
            "does not return a type",
        ),
        (
            "pure fn at(&self, n: Bool) -> Type;",
            "self.at(x)",
            "expects",
        ),
        (
            "pure fn at(&self, n: Int) -> Type;",
            "self.at()",
            "WrongArgCount",
        ),
        (
            "pure fn at(&self, n: Int) -> Type;",
            "self.at(missing)",
            "unbound",
        ),
        (
            "pure fn at(n: Int) -> Type;",
            "self.at(x)",
            "declared receiver",
        ),
        ("fn at(&self, n: Int) -> Type;", "self.at(x)", "pure"),
        (
            "pure fn other(&self, n: Int) -> Type;",
            "self.at(x)",
            "no declared method",
        ),
    ] {
        let source = format!(
            "type Fibers is protocol {{ {declaration} fn use_at(&self,x:Int,s:{use_site}); }};"
        );
        let error = register(&source).err().expect("refusal");
        assert!(error.contains(diagnostic), "{source}\n{error}");
    }
}

#[test]
fn source_results_distinguish_objects_and_arguments_at_a_call() {
    let protocol = "type Fibers is protocol { pure fn at(&self, n:Int) -> Type;
        fn keep(&self, n:Int, value:self.at(n)) -> self.at(n); };";
    for body in [
        "value",
        "a.keep(n,value)",
        "identity(a,n,value)",
        "let x:a.at(n)=value; x",
    ] {
        register(&format!(
            "{protocol}
          fn identity<F:Fibers>(p:&F,i:Int,v:p.at(i))->p.at(i){{v}}
          fn good<F:Fibers>(a:&F,b:&F,n:Int,m:Int,value:a.at(n))->a.at(n){{ {body} }}"
        ))
        .unwrap();
    }
    for body in [
        "b.keep(n,value)",
        "a.keep(m,value)",
        "identity(b,n,value)",
        "identity(a,m,value)",
        "let x:b.at(n)=value; x",
    ] {
        let source = format!(
            "{protocol}
          fn identity<F:Fibers>(p:&F,i:Int,v:p.at(i))->p.at(i){{v}}
          fn wrong<F:Fibers>(a:&F,b:&F,n:Int,m:Int,value:a.at(n))->a.at(n){{ {body} }}"
        );
        let error = register(&source)
            .err()
            .unwrap_or_else(|| panic!("accepted: {source}"));
        assert!(
            error.to_ascii_lowercase().contains("mismatch"),
            "{source}\n{error}"
        );
    }
}

#[test]
fn restriction_has_an_index_at_each_declared_endpoint() {
    let edges = "type Edges is protocol { type Object; type Arrow;
        pure fn source(f:Self.Arrow)->Self.Object;
        pure fn target(f:Self.Arrow)->Self.Object; };";
    let fibers = "type Fibers<C:Edges> is protocol {
        pure fn sections(&self,c:C.Object)->Type;
        fn restrict(&self,f:C.Arrow,s:self.sections(C.target(f)))->self.sections(C.source(f)); };";
    let checker = register(&format!("{edges}{fibers}")).unwrap();
    let protocols = checker.protocol_checker.read();
    let protocol = protocols
        .get_protocol_definition("indexed_methods.Fibers")
        .unwrap();
    let Type::Function {
        params,
        return_type,
        ..
    } = &protocol.methods.get(&"restrict".into()).unwrap().ty
    else {
        panic!("signature")
    };
    assert!(!checker.types_equivalent(&params[1], return_type));
    for (bad, diagnostic) in [
        (
            fibers.replace("C.target(f)", "C.missing(f)"),
            "no declared method",
        ),
        (fibers.replace("f:C.Arrow", "f:C.Object"), "expects"),
        (fibers.replace("C.target(f)", "C.target(0)"), "expects"),
    ] {
        let error = register(&format!("{edges}{bad}"))
            .err()
            .expect("invalid endpoint");
        assert!(error.contains(diagnostic), "{error}");
    }
}

#[test]
fn mutable_receivers_and_indices_cannot_be_stable_type_evidence() {
    let protocol = "type Fibers is protocol { pure fn at(&self,n:Int)->Type; };";
    for (reference, reason) in [
        ("&checked mut", "mutable reference"),
        ("&unsafe", "unchecked reference"),
        ("&unsafe mut", "unchecked reference"),
    ] {
        let source = format!("{protocol} fn bad<F:Fibers>(a:{reference} F,n:Int,v:a.at(n)){{}}");
        let error = register(&source).err().expect("unstable receiver");
        assert!(error.contains(reason), "{source}: {error}");
    }
    let error = register(&format!(
        "{protocol} fn bad<F:Fibers>(a:&mut F,n:Int,v:a.at(n)){{}}"
    ))
    .err()
    .unwrap();
    assert!(error.contains("mutable reference"), "{error}");
    let error = register(&format!(
        "{protocol} fn bad<F:Fibers>(a:&F,n:Int,v:c.at(n)){{}}"
    ))
    .err()
    .unwrap();
    assert!(error.contains("receiver"), "{error}");
}

#[test]
fn nested_index_terms_have_a_bounded_source_check() {
    let prefix = "type Step is protocol { pure fn advance(a:Int)->Int; };
        type Fibers<C:Step> is protocol { pure fn at(&self,n:Int)->Type;";
    let source = |depth: usize| {
        format!(
            "{prefix} fn use_at(&self,n:Int,v:self.at({}n{})); }};",
            "C.advance(".repeat(depth),
            ")".repeat(depth)
        )
    };
    register(&source(5)).unwrap();
    let error = register(&source(35)).err().expect("nesting rejection");
    assert!(error.contains("nesting limit"), "{error}");
}

#[test]
fn the_same_generic_protocol_applied_to_different_domains_uses_its_selected_domain() {
    let prefix = "type Fibers<I> is protocol {
        pure fn at(&self,i:I)->Type;
        fn transfer<F:Fibers<Bool>>(&self, p:&F, i:I, flag:Bool, a:p.at(flag), b:self.at(i)); };";
    register(prefix).unwrap();
    let bad = prefix.replace("a:p.at(flag)", "a:p.at(i)");
    let error = register(&bad)
        .err()
        .expect("Bool and I are distinct domains");
    assert!(error.contains("expects"), "{error}");
}

#[test]
fn a_static_type_method_preserves_its_indices_and_rejects_an_instance_receiver() {
    let source = "type Fibers is protocol {
        pure fn at(n:Int)->Type;
        fn pair(x:Int,y:Int,v:Self.at(x))->Self.at(y); };";
    let checker = register(source).unwrap();
    let registry = checker.protocol_checker.read();
    let protocol = registry
        .get_protocol_definition("indexed_methods.Fibers")
        .unwrap();
    let Type::Function {
        params,
        return_type,
        ..
    } = &protocol.methods.get(&"pair".into()).unwrap().ty
    else {
        panic!("pair signature")
    };
    assert!(!checker.types_equivalent(&params[2], return_type));
    let wrong = source.replace("fn at(n:Int)", "fn at(&self,n:Int)");
    let error = register(&wrong)
        .err()
        .expect("static call cannot supply self");
    assert!(error.contains("declared receiver"), "{error}");
}

#[test]
fn named_callable_inputs_are_instantiated_at_each_call_and_each_lexical_depth() {
    let family = "type Family is protocol {
        pure fn at(a:Int,b:Int)->Type;
        pure fn value(a:Int,b:Int)->Self.at(a,b);
    };";
    for (declaration, accepted) in [
        ("fn run<C:Family>() -> async fn(a:Int,b:Int)->C.at(a,b) { |x:Int,y:Int| C.value(x,y) }", true),
        ("fn run<C:Family>() -> async fn(a:Int,b:Int)->C.at(a,b) { |x:Int,y:Int| C.value(y,x) }", false),
        ("fn run<C:Family>(f:fn(x:Int,y:Int)->C.at(x,y)) -> C.at(11,27) { f(11,27) }", true),
        ("fn run<C:Family>(f:fn(x:Int,y:Int)->C.at(x,y)) -> C.at(27,11) { f(11,27) }", false),
        ("fn run<C:Family>(f:fn(x:Int,y:Int)->C.at(x,y)) -> fn(a:Int,b:Int)->C.at(a,b) { f }", true),
        ("fn run<C:Family>(f:fn(x:Int,y:Int)->C.at(x,y)) -> fn(a:Int,b:Int)->C.at(b,a) { f }", false),
        ("fn run<C:Family>(f:fn(x:Int)->fn(y:Int)->C.at(x,y)) -> C.at(11,27) { f(11)(27) }", true),
        ("fn run<C:Family>(f:fn(x:Int)->fn(y:Int)->C.at(x,y)) -> C.at(27,11) { f(11)(27) }", false),
        ("fn run<C:Family>(f:fn(x:Int)->fn(x:Int)->C.at(x,x)) -> C.at(27,27) { f(11)(27) }", true),
        ("fn run<C:Family>(f:fn(x:Int)->fn(x:Int)->C.at(x,x)) -> C.at(11,11) { f(11)(27) }", false),
        ("fn run<C:Family>(f:fn<T>(t:T,x:Int,y:Int)->C.at(x,y)) -> C.at(11,27) { f(7,11,27) }", true),
        ("fn run<C:Family>(f:fn<T>(t:T,x:Int,y:Int)->C.at(x,y)) -> C.at(27,11) { f(7,11,27) }", false),
        ("fn run<C:Family>() -> fn(a:Int,b:Int)->C.at(a,b) { |x:Int,y:Int| C.value(x,y) }", true),
        ("fn run<C:Family>() -> fn(a:Int,b:Int)->C.at(a,b) { |x:Int,y:Int| C.value(y,x) }", false),
        ("fn run<C:Family>(p:C.at(11,11), f:fn(x:Int,p:C.at(x,x))->C.at(x,x)) -> C.at(11,11) { f(11,p) }", true),
        ("fn run<C:Family>(p:C.at(27,27), f:fn(x:Int,p:C.at(x,x))->C.at(x,x)) -> C.at(11,11) { f(11,p) }", false),
        ("fn run<C:Family>() -> fn(x:Int,p:C.at(x,x))->C.at(x,x) { |x:Int,p| p }", true),
        ("fn run<C:Family>(x:Int, f:fn(Int where |x| true)->C.at(x,x)) -> C.at(x,x) { f(27) }", true),
        ("fn run<C:Family>(f:fn(Int where |x| true)->C.at(x,x)) -> Int { 3 }", false),
        ("fn run<C:Family>(f:fn(x:Int,x:Int)->C.at(x,x)) -> Int { 3 }", false),
        ("fn run<C:Family>(f:fn(v:C.at(x,x),x:Int)->Int) -> Int { 3 }", false),
        ("fn run<C:Family>(f:fn(x:Bool,y:Int)->C.at(x,y)) -> Int { 3 }", false),
    ] {
        let result = register(&format!("{family} {declaration}"));
        assert_eq!(result.is_ok(), accepted, "{declaration}: {:?}", result.err());
    }
}

#[test]
fn pure_callable_indices_keep_the_operation_and_ordered_arguments() {
    let family =
        "type Family is protocol { pure fn at(x:Int)->Type; pure fn value(x:Int)->Self.at(x); };";
    for (declaration, accepted) in [
        (
            "fn preserve<C:Family>(f:pure fn(Int,Int)->Int,x:Int,y:Int,p:C.at(f(x,y)))->C.at(f(x,y)){p}",
            true,
        ),
        (
            "fn swap<C:Family>(f:pure fn(Int,Int)->Int,x:Int,y:Int,p:C.at(f(x,y)))->C.at(f(y,x)){p}",
            false,
        ),
        (
            "fn compose<C:Family>(f:pure fn(Int)->Int,g:pure fn(Int)->Int,x:Int,p:C.at(f(g(x))))->C.at(f(g(x))){p}",
            true,
        ),
        (
            "fn reverse<C:Family>(f:pure fn(Int)->Int,g:pure fn(Int)->Int,x:Int,p:C.at(f(g(x))))->C.at(g(f(x))){p}",
            false,
        ),
        (
            "fn make<C:Family>(f:pure fn(Int)->Int)->fn(x:Int)->C.at(f(x)){|x:Int| C.value(f(x))}",
            true,
        ),
        (
            "fn wrong<C:Family>(f:pure fn(Int)->Int,g:pure fn(Int)->Int)->fn(x:Int)->C.at(f(x)){|x:Int| C.value(g(x))}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:pure fn(Int)->Int)->fn(x:Int)->C.at(f(x)){|x:Int| C.value(f(27))}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:pure fn(Int,Int)->Int,x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:pure fn(Bool)->Int,x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:pure fn(Int)->Bool,x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:fn(Int)->Int,x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
        (
            "fn wrong<C:Family>(f:async fn(Int)->Int,x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
        (
            "context Data { fn value()->Int; } fn wrong<C:Family>(f:pure fn(Int)->Int using[Data],x:Int,p:C.at(f(x)))->Int{x}",
            false,
        ),
    ] {
        let source = format!("{family} {declaration}");
        let result = register(&source);
        assert_eq!(
            result.is_ok(),
            accepted,
            "{declaration}: {:?}",
            result.err()
        );
    }
}

#[test]
fn pure_callable_properties_are_checked_for_arguments_bounds_and_record_fields() {
    for (source, accepted) in [
        ("pure fn run(f:&pure fn(Int)->Int,x:Int)->Int{f(x)}", true),
        ("pure fn run(f:&fn(Int)->Int,x:Int)->Int{f(x)}", false),
        ("type Action is pure fn(Int)->Int; pure fn run(f:&Action,x:Int)->Int{f(x)}",true),
        ("type Action is fn(Int)->Int; pure fn run(f:&Action,x:Int)->Int{f(x)}",false),
        ("type Data is {n:Int}; fn run(f:&Data,x:Int)->Int{f(x)}",false),
        // Releasing an owned closure may also release its captured environment.
        ("pure fn run(f:pure fn(Int)->Int,x:Int)->Int{f(x)}", false),
        ("fn weaken(f:pure fn(Int)->Int)->fn(Int)->Int{f}", true),
        ("fn strengthen(f:fn(Int)->Int)->pure fn(Int)->Int{f}", false),
        ("fn run(f:pure fn<T>(T)->T)->Int{f(27)}", true),
        (
            "fn require<F:pure fn(Int)->Int>(f:F)->Int{f(11)} fn run(g:pure fn(Int)->Int)->Int{require(g)}",
            true,
        ),
        (
            "fn require<F:pure fn(Int)->Int>(f:F)->Int{f(11)} fn run(g:fn(Int)->Int)->Int{require(g)}",
            false,
        ),
        (
            "type Ops is {action:pure fn(Int)->Int}; fn run(f:pure fn(Int)->Int)->Ops{Ops{action:f}}",
            true,
        ),
        (
            "type Ops is {action:pure fn(Int)->Int}; fn run(f:fn(Int)->Int)->Ops{Ops{action:f}}",
            false,
        ),
        (
            "fn accept(f:pure fn(&mut Int)->Int)->Int{11} fn write(x:&mut Int)->Int{*x=27; *x} fn run()->Int{accept(write)}",
            false,
        ),
        ("pure fn write(x:&mut Int)->Int{*x=27; *x}", false),
    ] {
        let result = register(source);
        assert_eq!(result.is_ok(), accepted, "{source}: {:?}", result.err());
    }
}

#[test]
fn nested_pure_index_applications_are_bounded_on_the_ordinary_stack() {
    for (depth, accepted) in [(8, true), (40, false)] {
        let nested = format!("{}x{}", "f(".repeat(depth), ")".repeat(depth));
        let source = format!("type Family is protocol{{pure fn at(x:Int)->Type;}}; fn run<C:Family>(f:pure fn(Int)->Int,x:Int,p:C.at({nested}))->Int{{x}}");
        let result=register(&source);
        assert_eq!(result.is_ok(),accepted,"{depth}: {:?}",result.err());
    }
}


#[test]
fn dependent_indices_preserve_named_pure_declarations_and_ordered_arguments() {
    let api = "type Family is protocol { pure fn at(x:Int)->Type; };
        pure fn first(a:Int,b:Int)->Int{a-b}
        pure fn second(a:Int,b:Int)->Int{b-a}
        pure fn identity<T>(x:T)->T{x}
        fn ordinary(a:Int,b:Int)->Int{a-b}";
    for (input, output, accepted) in [
        ("first(a,b)", "first(a,b)", true),
        ("first(a,b)", "first(b,a)", false),
        ("first(a,b)", "second(a,b)", false),
        ("first(identity(a),b)", "first(identity<Int>(a),b)", true),
        ("first(identity(a),b)", "first(a,identity(b))", false),
        ("identity<Bool>(a)", "identity<Bool>(a)", false),
        ("first(a,true)", "first(a,true)", false),
        ("first(a)", "first(a)", false),
        ("ordinary(a,b)", "ordinary(a,b)", false),
    ] {
        let source = format!("{api} fn use_index<F:Family>(a:Int,b:Int,w:F.at({input}))->F.at({output}){{w}}");
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}, {:?}", result.err());
    }
}

#[test]
fn an_indexed_declaration_obeys_scope_and_lexical_value_shadowing() {
    let api = "type Family is protocol { pure fn at(x:Int)->Type; };";
    for (declaration, inputs, expression, accepted) in [
        ("pure fn selected(x:Int)->Int{x}", "", "selected(a)", true),
        ("pure fn selected(x:Int)->Int{x}", "selected:pure fn(Int)->Int,", "selected(a)", true),
        ("pure fn selected(x:Int)->Int{x}", "selected:fn(Int)->Int,", "selected(a)", false),
        ("pure fn selected(x:Int)->Int{x}", "selected:Bool,", "selected(a)", false),
        ("unsafe fn selected(x:Int)->Int{x}", "", "selected(a)", false),
        ("context Source {} fn selected(x:Int)->Int using [Source]{x}", "", "selected(a)", false),
        ("pure fn selected<T>(x:T)->T where T=Int{x}", "", "selected(a)", true),
        ("pure fn selected<T>(x:T)->T where T=Bool{x}", "", "selected(a)", false),
    ] {
        let source = format!("{api} {declaration} fn use_index<F:Family>({inputs}a:Int,w:F.at({expression}))->F.at({expression}){{w}}");
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}, {:?}", result.err());
    }
}


#[test]
fn nested_indexed_declarations_have_a_bounded_ordinary_stack() {
    let family = "type Family is protocol { pure fn at(x:Int)->Type; };";
    for (depth, accepted) in [(8, true), (40, false)] {
        let nested = format!("{}a{}", "identity(".repeat(depth), ")".repeat(depth));
        let source = format!("{family} pure fn identity(x:Int)->Int{{x}} fn use_index<F:Family>(a:Int,w:F.at({nested}))->Int{{a}}");
        assert_eq!(register(&source).is_ok(), accepted, "{depth}");
    }
    let cycle = format!("{family} pure fn repeat<F:Family>(x:Int)->F.at(repeat<F>(x)){{x}}");
    assert!(register(&cycle).is_err());

    let mut chain = family.to_owned();
    for i in 0..40 {
        chain.push_str(&format!("pure fn item{i}<F:Family>(x:Int)->F.at(item{}<F>(x)){{x}} ", i + 1));
    }
    chain.push_str("pure fn item40<F:Family>(x:Int)->Int{x}");
    assert!(register(&chain).is_err());

    // Valid telescope chain exceeding the old unoptimized 5-level stack crash,
    // exercising dependent return types and tuple projections without growing
    // type-tree height beyond the structural substitution depth budget.
    let mut valid_chain = String::from(
        "type Family is protocol { pure fn at(x:Int)->Type; pure fn witness(x:Int)->Self.at(x); }; ",
    );
    for i in 0..8 {
        valid_chain.push_str(&format!(
            "pure fn step{i}<F:Family>(x:Int)->(Int, F.at(x)) where F.at(step{}<F>(0).0)=F.at(step{}<F>(0).0){{(x, F.witness(x))}} ",
            i + 1,
            i + 1
        ));
    }
    valid_chain.push_str("pure fn step8<F:Family>(x:Int)->(Int, F.at(x)){(x, F.witness(x))}");
    let valid_result = register(&valid_chain);
    assert!(
        valid_result.is_ok(),
        "valid depth-8 indexed chain failed: {:?}",
        valid_result.err()
    );

    // Exact depth-16 boundary acceptance and depth-17 rejection in both
    // forward and reverse declaration orders on an ordinary thread stack.
    for reverse in [false, true] {
        for (depth, accepted) in [(16usize, true), (17usize, false)] {
            let mut decls = Vec::with_capacity(depth + 1);
            for i in 0..depth {
                decls.push(format!(
                    "pure fn step{i}<F:Family>(x:Int)->Int where F.at(step{}<F>(0))=F.at(step{}<F>(0)){{x}}",
                    i + 1,
                    i + 1
                ));
            }
            decls.push(format!("pure fn step{depth}<F:Family>(x:Int)->Int{{x}}"));
            if reverse {
                decls.reverse();
            }
            let source = format!("{family} {}", decls.join(" "));
            let result = register(&source);
            assert_eq!(
                result.is_ok(),
                accepted,
                "reverse={reverse} depth={depth}: {:?}",
                result.err()
            );
            if !accepted {
                let err = format!("{:?}", result.err());
                assert!(
                    err.contains("cyclic or over-nested indexed function signature"),
                    "reverse={reverse} depth={depth}: {err}"
                );
            }
        }
    }

    // Mutual cycle rejection.
    let mutual = format!(
        "{family} pure fn even<F:Family>(x:Int)->F.at(odd<F>(x)){{x}} pure fn odd<F:Family>(x:Int)->F.at(even<F>(x)){{x}}"
    );
    let mutual_err = format!("{:?}", register(&mutual).err().expect("expected mutual cycle error"));
    assert!(
        mutual_err.contains("cyclic or over-nested indexed function signature"),
        "{mutual_err}"
    );

    // Diamond DAG: O(V+E) acceptance at depth 16, rejection at depth 17.
    for (depth, accepted) in [(16usize, true), (17usize, false)] {
        let mut dag = family.to_owned();
        dag.push(' ');
        for i in 0..depth {
            let next = i + 1;
            if next == depth {
                dag.push_str(&format!(
                    "pure fn a{i}<F:Family>(x:Int)->Int where F.at(leaf<F>(0))=F.at(leaf<F>(0)){{x}} \
                     pure fn b{i}<F:Family>(x:Int)->Int where F.at(leaf<F>(0))=F.at(leaf<F>(0)){{x}} "
                ));
            } else {
                dag.push_str(&format!(
                    "pure fn a{i}<F:Family>(x:Int)->Int where F.at(a{next}<F>(0))=F.at(a{next}<F>(0)), F.at(b{next}<F>(0))=F.at(b{next}<F>(0)){{x}} \
                     pure fn b{i}<F:Family>(x:Int)->Int where F.at(a{next}<F>(0))=F.at(a{next}<F>(0)), F.at(b{next}<F>(0))=F.at(b{next}<F>(0)){{x}} "
                ));
            }
        }
        dag.push_str("pure fn leaf<F:Family>(x:Int)->Int{x}");
        let result = register(&dag);
        assert_eq!(result.is_ok(), accepted, "diamond depth={depth}: {:?}", result.err());
        if !accepted {
            let err = format!("{:?}", result.err());
            assert!(
                err.contains("cyclic or over-nested indexed function signature"),
                "diamond depth={depth}: {err}"
            );
        }
    }
}

const TUPLE_CATALOG: &str = "type Catalog is protocol { pure fn at(key:Int)->Type; };";

fn dependent_tuple_cases(cases: &[(&str, bool)]) {
    for (body, accepted) in cases {
        let source = format!("{TUPLE_CATALOG}\n{body}");
        let result = register(&source);
        assert_eq!(result.is_ok(), *accepted, "{body}: {:?}", result.err());
    }
}

#[test]
fn dependent_tuple_introduction_and_projection_use_the_actual_earlier_values() {
    dependent_tuple_cases(&[
        ("fn pack<C:Catalog>(n:Int,w:C.at(n))->(key:Int,C.at(key)){(n,w)}", true),
        ("fn pack<C:Catalog>(n:Int,m:Int,w:C.at(n))->(key:Int,C.at(key)){(m,w)}", false),
        ("fn pack<C:Catalog>(w:C.at(11))->(key:Int,C.at(key)){(11,w)}", true),
        ("fn pack<C:Catalog>(w:C.at(11))->(key:Int,C.at(key)){(27,w)}", false),
        ("fn second<C:Catalog>(p:(key:Int,C.at(key)))->C.at(p.0){p.1}", true),
        ("fn second<C:Catalog>(p:(key:Int,C.at(key)),q:(other:Int,C.at(other)))->C.at(q.0){p.1}", false),
        ("fn inner<C:Catalog>(p:(key:Int,(j:Int,C.at(key))))->(n:Int,(h:Int,C.at(n))){p}", true),
        ("fn inner<C:Catalog>(p:(key:Int,(j:Int,C.at(key))))->(n:Int,(h:Int,C.at(h))){p}", false),
        ("fn bad<C:Catalog>(p:(C.at(n),n:Int)){}", false),
        ("fn duplicate<C:Catalog>(p:(n:Int,n:Int,C.at(n))){}", false),
        ("fn outside<C:Catalog>(p:(Int where |n| true,C.at(n))){}", false),
        ("fn outside()->(Int where |bound| true,Int where |w| w==bound){(11,27)}", false),
        ("fn unchecked()->(key:Int,Int where |w| w==key){(11,27)}", false),
    ]);
    for (actual, accepted) in [("(n,w)", true), ("(m,w)", false)] {
        let source = format!(
            "type Members is protocol {{ pure fn at(k:Int)->Type; pure fn witness(p:(key:Int,Self.at(key)))->Type; }};
             fn field<C:Members>(n:Int,m:Int,w:C.at(n),p:C.witness((n,w)))->C.witness({actual}){{p}}"
        );
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}: {:?}", result.err());
    }
}

#[test]
fn destructuring_opens_a_distinct_package_for_each_dependent_tuple() {
    const PACKAGE: &str = "(key:Int,fn(C.at(key))->Int,C.at(key))";
    for (params, body, accepted) in [
        ("a:$", "let (_,op,w)=a;op(w)", true),
        ("a:$,b:$", "let (_,op,_)=a;let (_,_,w)=b;op(w)", false),
        ("a:$", "match a {(_,op,w)=>op(w)}", true),
        ("a:$,b:$", "match a {(_,op,_)=>match b {(_,_,w)=>op(w)}}", false),
        ("(_,op,w):$", "op(w)", true),
        ("(_,op,_):$,(_,_,w):$", "op(w)", false),
    ] {
        let params = params.replace('$', PACKAGE);
        let source = format!("{TUPLE_CATALOG} fn unpack<C:Catalog>({params})->Int{{{body}}}");
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}: {:?}", result.err());
    }
}

#[test]
fn tuple_stores_and_borrows_preserve_the_type_of_every_live_sibling() {
    dependent_tuple_cases(&[
        ("fn change<C:Catalog>(r:&mut (k:Int,C.at(k)),n:Int){r.0=n;}", false),
        ("fn take(n:&mut Int){} fn change<C:Catalog>(r:&mut (k:Int,C.at(k))){take(&mut r.0);}", false),
        ("fn change<C:Catalog>(r:&mut (k:Int,C.at(k))){let(first,_)=r;*first=27;}", false),
        ("fn change<C:Catalog>(r:&mut (k:Int,C.at(k))){let(ref mut first,_)=r;*first=27;}", false),
        ("fn change<C:Catalog>(r:&mut (k:Int,j:Int,C.at(j)),n:Int){r.0=n;}", true),
        ("fn change(r:&mut (Int,Bool)){let(first,_)=r;*first=27;}", true),
        ("fn replace<C:Catalog>(r:&mut (k:Int,&C.at(k)),q:(j:Int,&C.at(j))){*r=q;}", true),
        ("fn replace<C:Catalog>(r:&mut (k:Int,C.at(k)),q:(j:Int,C.at(j))){*r=q;}", false),
    ]);
}

#[test]
fn nested_tuple_binders_keep_their_identity_without_source_locations() {
    fn coalesce_spans(ty: &mut verum_ast::Type) {
        if let verum_ast::TypeKind::Tuple(parts) = &mut ty.kind {
            ty.span = verum_ast::Span::default();
            for part in parts {
                if matches!(part.kind, verum_ast::TypeKind::Tuple(_)) {
                    part.span = verum_ast::Span::default();
                }
            }
        }
    }
    for (result_key, accepted) in [("first", true), ("second", false)] {
        let source = format!("{TUPLE_CATALOG} fn keep<C:Catalog>(p:(outer:Int,(inner:Int,C.at(outer))))->(first:Int,(second:Int,C.at({result_key}))){{p}}");
        let mut module = Parser::new(&source).parse_module().unwrap();
        let verum_ast::ItemKind::Function(function) = &mut module.items[1].kind else { panic!("expected function") };
        let verum_ast::decl::FunctionParamKind::Regular{ty,..} = &mut function.params[0].kind else { panic!("expected parameter") };
        coalesce_spans(ty);
        coalesce_spans(function.return_type.as_mut().unwrap());
        let result = check_module(&module);
        assert_eq!(result.is_ok(), accepted, "{source}: {:?}", result.err());
    }
}

#[test]
fn capturing_a_pure_generic_mapper_preserves_its_result_lifetimes_and_properties() {
    let wrap = "fn wrap<R>(f:pure fn(Int)->R)->pure fn(Int)->R { move |n:Int|->R { f(n) } }";
    for (declaration, accepted) in [
        ("pure fn plus(n:Int)->Int{n+3} fn build()->pure fn(Int)->Int{wrap(plus)}", true),
        ("fn build(f:fn(Int)->Int)->pure fn(Int)->Int{wrap(f)}", false),
        ("fn build(f:async fn(Int)->Int)->pure fn(Int)->Int{wrap(f)}", false),
        ("fn build()->pure fn(Int)->&Int{let n=27;wrap(move |_:Int|->&Int {&n})}", false),
    ] {
        let source = format!("{wrap} {declaration}");
        let result = register(&source);
        assert_eq!(result.is_ok(), accepted, "{source}, {:?}", result.err());
    }
}
