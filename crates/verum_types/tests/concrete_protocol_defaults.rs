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
    let mut registry = ModuleRegistry::new();
    for (owner, source) in [("provider", provider), ("client", client.as_str())] {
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
