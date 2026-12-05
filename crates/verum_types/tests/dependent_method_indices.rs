use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker};

fn register(source: &str) -> Result<TypeChecker, String> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path("indexed_methods");
    let mut errors: Vec<_> = checker
        .prepare_module_declarations(&module)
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
