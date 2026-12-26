//! Closure signatures and frame conventions belong to their producer, not names.
#![cfg(feature = "codegen")]
use verum_fast_parser::Parser;
use verum_vbc::{
    TypeId, TypeRef, VbcModule,
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn compile(source: &str) -> VbcModule {
    VbcCodegen::new().compile_module(&Parser::new(source).parse_module().unwrap()).unwrap()
}

#[test]
fn source_and_wire_keep_user_parameters_separate_from_the_environment() {
    let original = compile("fn main()->Int {let callback:fn(Int)->Int=|value:Int| value+1;callback(72)}");
    let wire = deserialize_module(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, wire] {
        let declaration = module.functions.iter().find(|f| f.closure_capture_count.is_some()).unwrap();
        assert_eq!(declaration.closure_capture_count, Some(0));
        assert_eq!(declaration.callable_parameter_count(), Some(1));
        assert_eq!(declaration.params.len(), 2);
        assert_eq!(declaration.semantic_params.as_ref().unwrap()[0], None);
        assert_eq!(declaration.semantic_callable_signature(), Some(TypeRef::Function {
            is_async: false,
            params: vec![TypeRef::Concrete(TypeId::INT)],
            return_type: Box::new(TypeRef::Concrete(TypeId::INT)),
            contexts: Default::default(),
        }));
        let entry = module.find_function_by_name("main").unwrap();
        assert_eq!(Interpreter::new(module.into()).execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_missing_closure_parameter_is_refused_before_abi_lowering() {
    let ast = Parser::new("fn main()->Int {let callback=|value| value;73}").parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("owned closure parameter requires a complete declaration"), "{error}");
}

#[test]
fn abi_parameter_types_cannot_replace_missing_semantic_evidence() {
    let mut module = compile("fn known()->Int {73} fn main()->Int {let selected:fn()->Int=known;let copied=selected;copied()}");
    let known = module.find_function_by_name("known").unwrap();
    module.functions.iter_mut().find(|f| f.id == known).unwrap().semantic_params = None;
    let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let entry = wire.find_function_by_name("main").unwrap();
    let error = Interpreter::new(wire.into()).execute_function(entry).unwrap_err();
    assert!(error.to_string().contains("function lacks its semantic signature"), "{error}");
}

#[test]
fn malformed_environment_layout_and_old_wire_markers_are_refused() {
    let module = compile("fn main()->Int {let callback:fn()->Int=|| 73;callback()}");
    let index = module.functions.iter().position(|f| f.closure_capture_count.is_some()).unwrap();
    for corrupt_parameter in [false, true] {
        let mut changed = module.clone();
        if corrupt_parameter {
            changed.functions[index].params[0].type_ref = TypeRef::Concrete(TypeId::INT);
        } else {
            changed.functions[index].closure_capture_count = Some(u16::MAX);
        }
        let error = serialize_module(&changed).unwrap_err();
        assert!(error.to_string().contains("requires its parameter and register layout"), "{error}");
    }
    let bytes = serialize_module(&module).unwrap();
    let error = wire_version::probe_floor(&bytes, 60).unwrap_err();
    assert!(error.to_string().contains("closure environment convention requires VBC minor 61"), "{error}");
}

#[test]
fn changing_the_environment_invalidates_the_body_receipt() {
    let module = compile("fn probe(value:Int)->Int {let copied=value;copied}");
    let mut declaration = module.functions.iter().find(|f| f.value_uses.is_some()).unwrap().clone();
    let plan = declaration.value_uses.as_ref().unwrap().clone();
    assert!(plan.matches_signature(&declaration));
    declaration.closure_capture_count = Some(0);
    assert!(!plan.matches_signature(&declaration));
}

#[test]
fn formation_cannot_substitute_a_different_environment_layout() {
    let mut module = compile("fn main()->Int {let value=73;let callback:fn()->Int=|| value;callback()}");
    let declaration = module.functions.iter_mut().find(|f| f.closure_capture_count.is_some()).unwrap();
    assert_eq!(declaration.closure_capture_count, Some(1));
    declaration.closure_capture_count = Some(0);
    let entry = module.find_function_by_name("main").unwrap();
    let error = Interpreter::new(module.into()).execute_function(entry).unwrap_err();
    assert!(error.to_string().contains("capture count differs from its declared environment"), "{error}");
}

#[test]
fn a_terminal_while_supplies_the_declared_unit_result_to_a_generic_writer() {
    let writer = r#"
        fn write<F: fn(&mut Int) -> ()>(writer: F) -> Int {
            let mut value = 0;
            writer(&mut value);
            value
        }
        fn count(limit: Int) -> Int {
            write(|value: &mut Int| {
                let mut index = 0;
                while index < limit {
                    *value = *value + 1;
                    index = index + 1;
                }
            })
        }
        fn main() -> Int { count(0) + count(73) }
    "#;
    let original = compile(writer);
    let wire = deserialize_module(&serialize_module(&original).unwrap()).unwrap();
    for module in [original, wire] {
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
    let incompatible = writer.replace("fn(&mut Int) -> ()", "fn(&mut Int) -> Int");
    let ast = Parser::new(&incompatible).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(error.to_string().contains("conflicting source argument evidence for `writer`"), "{error}");
}

#[test]
fn dependent_app_and_pure_callable_closure_parameters_certify_semantic_signatures() {
    let source = r#"
        public type HottPath<A>(a: A, b: A) is @builtin_path;
        public type Fiber<A, B>(f: pure fn(A) -> B, b: B) is {
            point: A,
            path: HottPath<B>(f(point), b),
        };
        public pure fn ap<A, B>(
            f: fn(A) -> B,
            x: A,
            y: A,
            p: HottPath<A>(x, y),
        ) -> HottPath<B>(f(x), f(y)) {
            let _ = (f, x, y, p);
            @builtin_refl(f(x))
        }
        public fn project_fiber<A, B>(
            f: pure fn(A) -> B,
            b: B,
            x: Fiber<A, B>(f, b),
            y: Fiber<A, B>(f, b),
            p: HottPath<Fiber<A, B>(f, b)>(x, y),
        ) -> HottPath<A>(x.point, y.point) {
            ap(fn(fib: Fiber<A, B>(f, b)) -> fib.point, x, y, p)
        }
        public fn pass_pure<A, B>(g: fn(pure fn(A) -> B) -> B, f: pure fn(A) -> B) -> B {
            g(f)
        }
        public fn wrap_pure<A, B>(a: A, f: pure fn(A) -> B) -> B {
            pass_pure(|h: pure fn(A) -> B| h(a), f)
        }
        public fn sigma_fst<A, B: fn(A) -> Type>(
            s1: (a: A, B(a)),
            s2: (a: A, B(a)),
            p: HottPath<(a: A, B(a))>(s1, s2),
        ) -> HottPath<A>(s1.0, s2.0) {
            ap(fn(s: (a: A, B(a))) -> s.0, s1, s2, p)
        }
        public fn consume_path<A>(
            x: A,
            y: A,
            p: HottPath<A>(x, y),
            f: fn(HottPath<A>(x, y)) -> HottPath<A>(x, y),
        ) -> HottPath<A>(x, y) {
            f(p)
        }
        public fn wrap_path<A>(x: A, y: A, p: HottPath<A>(x, y)) -> HottPath<A>(x, y) {
            consume_path(x, y, p, fn(q: HottPath<A>(x, y)) -> q)
        }
    "#;
    let module = compile(source);
    let closures: Vec<_> = module
        .functions
        .iter()
        .filter(|f| f.closure_capture_count.is_some())
        .collect();
    assert_eq!(closures.len(), 4, "expected dependent-app, pure-callable, sigma, and path closures");
    for closure in closures {
        assert!(
            closure.semantic_callable_signature().is_some(),
            "closure {:?} must publish a semantic callable signature",
            closure.name
        );
    }

    // Negative control: wrong dependent value-argument arity must NOT certify a signature.
    let bad_arity = source.replace("fn(fib: Fiber<A, B>(f, b))", "fn(fib: Fiber<A, B>(f))");
    let ast = Parser::new(&bad_arity).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(
        error.to_string().contains("source argument evidence")
            || error.to_string().contains("complete declaration"),
        "expected malformed DependentApp closure parameter to be rejected, got: {error}"
    );
}

#[test]
fn generic_dependent_return_call_instantiates_carrier_for_outer_generic_callee() {
    let source = r#"
        public type HottPath<A>(a: A, b: A) is @builtin_path;
        public pure fn refl<A>(x: A) -> HottPath<A>(x, x) {
            @builtin_refl(x)
        }
        public type Fiber<A, B>(f: pure fn(A) -> B, b: B) is {
            point: A,
            path: HottPath<B>(f(point), b),
        };
        public pure fn fiber<A, B>(
            f: pure fn(A) -> B,
            b: B,
            point: A,
            path: HottPath<B>(f(point), b),
        ) -> Fiber<A, B>(f, b) {
            Fiber { point, path }
        }
        public type IsContrMap<A, B>(f: pure fn(A) -> B) is {
            center_point: pure fn(b: B) -> A,
            center_path: pure fn(b: B) -> HottPath<B>(f(center_point(b)), b),
            contraction: pure fn(b: B, fib: Fiber<A, B>(f, b)) -> HottPath<Fiber<A, B>(f, b)>(
                fiber(f, b, center_point(b), center_path(b)),
                fib,
            ),
        };
        public pure fn ap<A, B>(
            f: fn(A) -> B,
            a: A,
            b: A,
            p: HottPath<A>(a, b),
        ) -> HottPath<B>(f(a), f(b)) {
            let _ = (f, a, b, p);
            @builtin_refl(f(a))
        }
        public fn retraction_from_contr_map<A, B>(
            f: pure fn(A) -> B,
            cm: IsContrMap<A, B>(f),
        ) -> fn(A) -> HottPath<A>((cm.center_point)(f(a)), a) {
            let inv = cm.center_point;
            let sec = cm.center_path;
            let contr = cm.contraction;
            move |a: A| ap(
                fn(fib: Fiber<A, B>(f, f(a))) -> fib.point,
                fiber(f, f(a), inv(f(a)), sec(f(a))),
                fiber(f, f(a), a, refl(f(a))),
                contr(f(a), fiber(f, f(a), a, refl(f(a)))),
            )
        }
    "#;
    let module = compile(source);
    assert!(module.find_function_by_name("retraction_from_contr_map").is_some());

    // Negative control: refined return/param must NOT bypass refinement erasure via dependent carrier.
    let refined_generic = r#"
        public fn id<T>(x: T) -> T { x }
        public fn positive(x: Int{it > 0}) -> Int{it > 0} { x }
        public fn pass_refined(x: Int) -> Int {
            id(positive(x))
        }
    "#;
    let ast = Parser::new(refined_generic).parse_module().unwrap();
    let err = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(
        err.to_string().contains("source argument evidence"),
        "refined callee must not silently instantiate generic caller, got: {err}"
    );
}

#[path = "support/wire_version.rs"]
mod wire_version;
