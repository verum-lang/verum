//! A specialized bound may dispatch to an override or to its protocol's default.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{TypeChecker, TypeError};

fn check(provider: &str, name: &str, accepts: bool) {
    let client = format!(
        "mount provider.{{Reading,{name}}};
        fn check(xs:&[Reading])->Int {{
            let callback:fn()->Int = || {name}(xs); callback()
        }}"
    );
    check_client(provider, name, &client, accepts);
}

fn check_client(provider: &str, name: &str, client: &str, accepts: bool) {
    let mut registry = ModuleRegistry::new();
    for (owner, source) in [("provider", provider), ("client", client)] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(source, file).unwrap();
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, Text::from(source));
        info.exports = exports;
        registry.register(info);
    }
    let unit = registry.get_by_path("client").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("client");
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&unit.ast);
    let mut errors = checker.prepare_module_declarations(&unit.ast);
    checker.with_module_declarations(&unit.ast, |checker| {
        for item in &unit.ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    if accepts {
        assert!(errors.is_empty(), "{name}: {errors:?}");
    } else {
        assert!(
            errors.iter().any(
                |error| matches!(error, TypeError::Mismatch { expected, actual, .. }
            if expected.contains("excludes {Async}") && actual.contains("unrestricted"))
            ),
            "{name}: {errors:?}"
        );
    }
}

#[test]
fn nested_calls_in_the_selected_default_use_the_concrete_implementation() {
    let provider = r#"
        public type Measure<K> is protocol {
            fn sample(&self, n:Int)->Int;
            fn computed(&self, n:Int)->Int { self.sample(n) }
        };
        public type Reading is { public n:Int };
        async fn suspend(n:Int)->Int { n }
        static mut LATER: async fn(Int)->Int = suspend;
        implement Measure<Int> for Reading {
            fn sample(&self,n:Int)->Int { self.n + n }
        }
        implement Measure<Bool> for Reading {
            fn sample(&self,n:Int)->Int { unsafe { LATER(n) } }
        }
        public fn measured<T:Measure<Int>>(xs:&[T])->Int { xs[0].computed(5) }
        public fn delayed<T:Measure<Bool>>(xs:&[T])->Int { xs[0].computed(5) }
        public fn both(xs:&[Reading])->Int { delayed(xs) + measured(xs) }
    "#;
    check(provider, "measured", true);
    check(provider, "delayed", false);
    check(provider, "both", false);
}

#[test]
fn overrides_replace_defaults_for_each_selected_application() {
    let provider = r#"
        public type Measure<K> is protocol { fn computed(&self,n:Int)->Int { n } };
        public type Reading is { public n:Int };
        async fn suspend(n:Int)->Int { n }
        static mut LATER: async fn(Int)->Int = suspend;
        implement Measure<Int> for Reading {}
        implement Measure<Bool> for Reading {
            fn computed(&self,n:Int)->Int { unsafe { LATER(n) } }
        }
        public fn normal<T:Measure<Int>>(xs:&[T])->Int { xs[0].computed(5) }
        public fn delayed<T:Measure<Bool>>(xs:&[T])->Int { xs[0].computed(5) }
    "#;
    check(provider, "normal", true);
    check(provider, "delayed", false);
}

#[test]
fn a_synchronous_override_can_replace_a_suspending_default() {
    let provider = r#"
        async fn suspend(n:Int)->Int { n }
        static mut LATER: async fn(Int)->Int = suspend;
        public type Measure<K> is protocol {
            fn computed(&self,n:Int)->Int { unsafe { LATER(n) } }
        };
        public type Reading is { public n:Int };
        implement Measure<Int> for Reading {}
        implement Measure<Bool> for Reading { fn computed(&self,n:Int)->Int { self.n + n } }
        public fn inherited<T:Measure<Int>>(xs:&[T])->Int { xs[0].computed(5) }
        public fn replaced<T:Measure<Bool>>(xs:&[T])->Int { xs[0].computed(5) }
    "#;
    check(provider, "inherited", false);
    check(provider, "replaced", true);
}

const BORROWED_PROVIDER: &str = r#"
    public type Sink is protocol { fn write(&mut self, n:Int); };
    type Sums is { count:Int };
    type Deferred is {};
    async fn suspend(n:Int)->Int { n }
    static mut LATER: async fn(Int)->Int = suspend;
    implement Sink for Sums { fn write(&mut self,n:Int) { self.count += n; } }
    implement Sink for Deferred { fn write(&mut self,n:Int) { unsafe { LATER(n); } } }
    public type Measure is protocol {
        fn submit(&self, first:&mut Sink, second:&mut Sink);
        fn immediate(&self)->Int {
            let mut good = Sums { count:0 };
            let mut other = Deferred {};
            self.submit(&mut good, &mut other);
            good.count
        }
        fn postponed(&self)->Int {
            let mut good = Sums { count:0 };
            let mut other = Deferred {};
            self.submit(&mut other, &mut good);
            good.count
        }
    };
    public type Reading is { public n:Int };
    implement Measure for Reading {
        fn submit(&self, first:&mut Sink, second:&mut Sink) { first.write(self.n); }
    }
    public fn measured<T:Measure>(xs:&[T])->Int { xs[0].immediate() }
    public fn delayed<T:Measure>(xs:&[T])->Int { xs[0].postponed() }
    public fn combined(xs:&[Reading])->Int { delayed(xs) + measured(xs) }
    public fn open(sink:&mut Sink)->Int { sink.write(5); 5 }
"#;

#[test]
fn each_protocol_argument_keeps_its_own_concrete_dispatch() {
    check(BORROWED_PROVIDER, "measured", true);
    check(BORROWED_PROVIDER, "delayed", false);
    check(BORROWED_PROVIDER, "combined", false);
    check_client(
        BORROWED_PROVIDER,
        "open",
        "mount provider.{Sink,open};
         fn consume(sink:&mut Sink)->Int {
             let callback:fn(&mut Sink)->Int = |input| open(input); callback(sink)
         }",
        false,
    );
}

#[test]
fn a_shadowed_protocol_parameter_cannot_use_the_callers_implementation() {
    let replaced = BORROWED_PROVIDER.replace(
        "{ first.write(self.n); }",
        "{ let mut local = Deferred {}; let first:&mut Sink = &mut local; first.write(self.n); }",
    );
    check(&replaced, "measured", false);
}

#[test]
fn a_concrete_word_product_excludes_the_user_operator_path() {
    let provider = r#"
        public type Reading is { public n:Int };
        type Number is { n:Int };
        async fn suspend(n:Int)->Int { n }
        static mut LATER: async fn(Int)->Int = suspend;
        implement Number {
            fn mul(&self, other:&Number)->Number { Number { n: unsafe { LATER(self.n + other.n) } } }
        }
        fn product<T>(left:T, right:T)->T { @intrinsic("wrapping_mul", left, right) }
        fn object_product<T>(left:&T, right:&T)->T { @intrinsic("wrapping_mul", left, right) }
        public fn words(xs:&[Reading])->Int { product(xs[0].n, 7) }
        public fn objects(xs:&[Reading])->Int {
            let result = object_product(&Number { n:xs[0].n }, &Number { n:7 }); result.n
        }
    "#;
    check(provider, "words", true);
    check(provider, "objects", false);
}
