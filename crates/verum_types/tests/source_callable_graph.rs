//! Declaration preparation must bound shared source-call graphs without
//! borrowing another declaration's synchrony or overlooking a reachable call.
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use verum_ast::{FileId, ItemKind};
use verum_common::Text;
use verum_fast_parser::{Parser, VerumParser};
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{Type, TypeChecker, computational_properties::PropertyRequirement};

fn checker(source: &str) -> TypeChecker {
    let module = Parser::new(source)
        .parse_module()
        .expect("production grammar");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    let errors = checker.prepare_module_declarations(&module);
    assert!(errors.is_empty(), "{errors:?}");
    checker
}

fn bound(checker: &TypeChecker, name: &str) -> PropertyRequirement {
    let scheme = checker.ctx_env_lookup(name).expect("prepared declaration");
    let Type::Function {
        property_requirement,
        ..
    } = &scheme.ty
    else {
        panic!("expected callable, found {:?}", scheme.ty);
    };
    property_requirement.clone()
}

fn diamond(levels: usize) -> Text {
    let mut source = Text::from("fn leaf0()->Int {1}\n");
    for level in 1..=levels {
        let previous = level - 1;
        source.push_str(&format!(
            "fn leaf{level}()->Int {{leaf{previous}()+leaf{previous}()}}\n"
        ));
    }
    source
}

#[test]
fn shared_diamond_retains_a_synchronous_contract() {
    let checked = checker(&diamond(5));
    assert!(!bound(&checked, "leaf5").may_be_async());
}

#[test]
fn a_closed_recursive_component_excludes_suspension() {
    for source in [
        "fn first()->Int {first()}",
        "fn first()->Int {second()} fn second()->Int {first()}",
        "fn first()->Int {leaf()+second()} fn second()->Int {first()} fn leaf()->Int {1}",
    ] {
        assert_eq!(bound(&checker(source), "first"), PropertyRequirement::source_callable(false), "{source}");
    }
}

#[test]
fn a_recursive_component_checks_its_exits_and_contracts() {
    for source in [
        "fn first()->Int {second()} fn second()->Int {first()+leaf()} async fn leaf()->Int {1}",
        "fn first()->Int {leaf()+second()} fn second()->Int {first()} async fn leaf()->Int {1}",
        "fn first()->Int {second()} fn second()->Int {first()+missing()}",
        "fn first()->Int {second()} fn second()->Int requires missing_guard() {first()}",
        "fn first()->Int {second()} fn second()->Int ensures missing_guard() {first()}",
        "fn first()->Int {second()} fn second()->Int requires ready() {first()} async fn ready()->Bool {true}",
    ] {
        assert!(bound(&checker(source), "first").may_be_async(), "{source}");
    }
}

#[test]
fn a_declared_callback_bounds_calls_through_its_parameter() {
    for source in [
        "fn invoke(callback:fn(Int)->Int)->Int {callback(4)}",
        "fn invoke<F:fn(Int)->Int>(callback:F)->Int {callback(4)}",
        "fn invoke<F>(callback:F)->Int where F:fn(Int)->Int {callback(4)}",
    ] {
        // Invocation is bounded, but an unknown owned callback can run a
        // captured destructor when this function releases its last handle.
        assert!(bound(&checker(source), "invoke").may_be_async(), "{source}");
        let provider = format!("public {source}");
        let client = "mount provider.invoke; fn scalar(n:Int)->Int { n }
            fn check() { let selected:fn()->Int = || invoke(scalar); }";
        assert_callback_check(registry(&[
            ("provider", &provider), ("client", client),
        ]), true, source);
    }
    for source in [
        "fn invoke(callback:async fn(Int)->Int)->Int {callback(4)}",
        "fn invoke<F:async fn(Int)->Int>(callback:F)->Int {callback(4)}",
        "type Pending is async fn(Int)->Int;
         fn invoke(callback:Pending)->Int where Pending:fn(Int)->Int {callback(4)}",
        "fn invoke(callback:fn(Int)->Int, pending:async fn(Int)->Int)->Int {
             let callback = pending; callback(4)
         }",
        "fn invoke(callback:fn(Int)->Int, pending:async fn(Int)->Int)->Int {
             callback(4) + pending(4)
         }",
    ] {
        assert!(bound(&checker(source), "invoke").may_be_async(), "{source}");
    }
}

#[test]
fn lexical_variant_construction_keeps_the_selected_payload_call() {
    let source = "public type Answer is Good(Int) | Bad(Int);
        public fn mapped<F:fn(Int)->Int>(value:Answer, f:F)->Answer {
            match value { Good(n) => Good(f(n)), Bad(e) => Bad(e) }
        }
        fn pending(value:Answer, f:async fn(Int)->Int)->Answer {
            match value { Good(n) => Good(f(n)), Bad(e) => Bad(e) }
        }
        fn shadow(Good:async fn(Int)->Answer)->Answer { Good(3) }";
    let prepared = checker(source);
    assert!(bound(&prepared, "mapped").may_be_async());
    assert!(bound(&prepared, "pending").may_be_async());
    assert!(bound(&prepared, "shadow").may_be_async());
    let client = "mount provider.{mapped,Answer}; fn scalar(n:Int)->Int { n }
        fn check() { let selected:fn()->Answer = || mapped(Answer.Good(4), scalar); }";
    assert_callback_check(registry(&[
        ("provider", source), ("client", client),
    ]), true, source);
}

#[test]
fn async_leaves_and_unknown_callees_remain_unproved() {
    for source in [
        "async fn leaf()->Int {1} fn root()->Int {leaf()}",
        "fn root()->Int {missing()}",
        "fn leaf()->Int {1} fn root(leaf:async fn()->Int)->Int {leaf()}",
    ] {
        assert!(bound(&checker(source), "root").may_be_async(), "{source}");
    }
}

fn registry(providers: &[(&str, &str)]) -> ModuleRegistry {
    let mut registry = ModuleRegistry::new();
    for (owner, source) in providers {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let module = VerumParser::new()
            .parse_module_str(source, file)
            .expect("source grammar");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&module, id, &path).expect("source exports");
        let mut info = ModuleInfo::new(id, path, module, file, (*source).into());
        info.exports = exports;
        registry.register(info);
    }
    registry
}

#[test]
fn same_leaf_names_keep_their_declaring_owner() {
    let source = "fn accept()->Int {providers.ready.leaf()}
        fn refuse()->Int {providers.ready.leaf()+providers.pending.leaf()}";
    let registry = registry(&[
        ("providers.ready", "public fn leaf()->Int {1}"),
        ("providers.pending", "public async fn leaf()->Int {1}"),
        ("cog", source),
    ]);
    let module = registry.get_by_path("cog").unwrap();
    let mut checked = TypeChecker::with_minimal_context();
    checked.register_primitives();
    checked.set_module_registry_direct(registry);
    checked.set_current_module_path("cog");
    let errors = checked.prepare_module_declarations(&module.ast);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!bound(&checked, "accept").may_be_async());
    assert!(bound(&checked, "refuse").may_be_async());
}

#[test]
fn a_cycle_across_modules_preserves_the_exact_owner_of_an_exit() {
    let source = "fn entry(n:Int)->Int {providers.left.step(n)}";
    for (exit, synchronous) in [("public fn exit()->Int {0}", true),
                               ("public async fn exit()->Int {0}", false)] {
        let registry = registry(&[
            ("providers.left", "public fn step(n:Int)->Int {providers.right.step(n)}"),
            ("providers.right", "public fn step(n:Int)->Int {
                if n > 0 { providers.left.step(n-1) } else { providers.end.exit() }
            }"),
            ("providers.end", exit),
            ("cog", source),
        ]);
        let module = registry.get_by_path("cog").unwrap();
        let mut checked = TypeChecker::with_minimal_context();
        checked.register_primitives();
        checked.set_module_registry_direct(registry);
        checked.set_current_module_path("cog");
        let errors = checked.prepare_module_declarations(&module.ast);
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(!bound(&checked, "entry").may_be_async(), synchronous, "{exit}");
    }
}

#[test]
fn generated_same_span_declarations_cannot_share_a_proof() {
    let source = "type Ready is (); type Pending is ();
        implement Ready {fn leaf()->Int {1}}
        implement Pending {async fn leaf()->Int {1}}
        fn accept()->Int {Ready.leaf()+Ready.leaf()}
        fn refuse()->Int {Ready.leaf()+Pending.leaf()}";
    let mut module = Parser::new(source).parse_module().unwrap();
    let generated = verum_ast::Span::new(0, 0, FileId::new(7));
    for item in &mut module.items {
        if let ItemKind::Impl(implementation) = &mut item.kind {
            for item in &mut implementation.items {
                if let verum_ast::decl::ImplItemKind::Function(function) = &mut item.kind {
                    function.span = generated;
                    function.name.span = generated;
                }
            }
        }
    }
    let mut checked = TypeChecker::with_minimal_context();
    checked.register_primitives();
    let errors = checked.prepare_module_declarations(&module);
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!bound(&checked, "accept").may_be_async());
    assert!(bound(&checked, "refuse").may_be_async());
}

fn chain_bound(levels: usize) -> PropertyRequirement {
    let mut source = Text::from("fn leaf0()->Int {1}\n");
    for level in 1..=levels {
        source.push_str(&format!("fn leaf{level}()->Int {{leaf{}()}}\n", level - 1));
    }
    let registry = registry(&[("cog", &source)]);
    let module = registry.get_by_path("cog").unwrap();
    let mut checked = TypeChecker::with_minimal_context();
    checked.register_primitives();
    checked.set_module_registry_direct(registry);
    checked.set_current_module_path("cog");
    let ItemKind::Function(function) = &module.ast.items.last().unwrap().kind else {
        unreachable!()
    };
    checked.register_function_signature(function).unwrap();
    bound(&checked, &format!("leaf{levels}"))
}

#[test]
fn long_acyclic_graph_uses_the_ordinary_thread_stack() {
    assert!(!chain_bound(256).may_be_async());
}

#[test]
fn excessive_source_call_work_remains_unproved() {
    assert!(chain_bound(4097).may_be_async());
}

#[test]
fn shared_diamond_work_is_bounded() {
    const CHILD: &str = "VERUM_CALLABLE_DIAMOND_CHILD";
    if std::env::var_os(CHILD).is_some() {
        let checked = checker(&diamond(20));
        assert!(!bound(&checked, "leaf20").may_be_async());
        return;
    }
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "shared_diamond_work_is_bounded",
            "--nocapture",
            "--test-threads=1",
        ])
        .env(CHILD, "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(5);
    let timed_out = loop {
        if child.try_wait().unwrap().is_some() {
            break false;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            break true;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    let output = child.wait_with_output().unwrap();
    assert!(
        !timed_out && output.status.success(),
        "shared source-call work did not finish: timeout={timed_out}, status={}\n{}\n{}",
        output.status,
        Text::from_utf8_lossy(&output.stdout),
        Text::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn typed_method_chains_use_the_implementation_selected_by_the_consumer() {
    let provider = r#"
        public type Ready is { public number: Int };
        implement Ready {
            public fn leaf(&self)->Int { self.number }
            public fn middle(&self)->Int { self.leaf() }
            public fn read(&self)->Int { self.middle() }
        }
        public type Open is { public callback: async fn(Int)->Int };
        implement Open {
            public fn read(&self)->Int { (self.callback)(1) }
        }
        public type Pending is { public number: Int };
        implement Pending {
            public async fn leaf(&self)->Int { self.number }
            public fn middle(&self)->Int { self.leaf() }
            public fn read(&self)->Int { self.middle() }
        }
        public type Measure is protocol {
            fn read(&self)->Int;
            fn unit(&self)->Int;
        };
        public type Measured is { public ready: Ready };
        implement Measure for Measured {
            fn read(&self)->Int { self.ready.read() }
            fn unit(&self)->Int { 1 }
        }
        public type Deferred is { public open: Open };
        implement Measure for Deferred {
            fn read(&self)->Int { self.open.read() }
            fn unit(&self)->Int { 1 }
        }
        public type MeasuredOf<T> is { public ready: Ready, public tag: T };
        public type ScalarTag is protocol { fn code(&self)->Int; };
        implement ScalarTag for Int { fn code(&self)->Int { *self } }
        implement<T: ScalarTag> Measure for MeasuredOf<T> {
            fn read(&self)->Int { self.ready.read() }
            fn unit(&self)->Int { 1 }
        }
        public type DeferredOf<T> is { public open: Open, public tag: T };
        implement<T> Measure for DeferredOf<T> {
            fn read(&self)->Int { self.open.read() }
            fn unit(&self)->Int { 1 }
        }
        public type Alternative is protocol { fn read(&self)->Int; };
        public type Ambiguous is { public ready: Ready, public open: Open };
        implement Measure for Ambiguous {
            fn read(&self)->Int { self.ready.read() }
            fn unit(&self)->Int { 1 }
        }
        implement Alternative for Ambiguous {
            fn read(&self)->Int { self.open.read() }
        }
        public type Guarded is { public ready: Ready };
        implement Guarded {
            public unsafe fn leaf(&self)->Int { self.ready.read() }
            public fn read(&self)->Int { unsafe { self.leaf() } }
        }
        public type Indirect is { public open: Open };
        implement Indirect {
            public unsafe fn leaf(&self)->Int { self.open.read() }
            public fn read(&self)->Int { unsafe { self.leaf() } }
        }
    "#;
    for (receiver, accepts) in [
        ("Ready", true), ("Pending", false), ("Open", false),
        ("Measured", true), ("Deferred", false), ("Measure", false),
        ("MeasuredOf<Int>", true), ("MeasuredOf<Bool>", false), ("DeferredOf<Int>", false),
        ("Guarded", true), ("Indirect", false), ("Ambiguous", false),
    ] {
        let mounted = receiver.split('<').next().unwrap();
        let consumer = format!("mount provider.{mounted};
            fn call(input:{receiver})->Int {{
                let read:fn({receiver})->Int = |value| value.read();
                read(input)
            }}
            fn infer_first(input:{receiver})->Int {{
                let inferred = |value:{receiver}| value.read();
                let read:fn({receiver})->Int = inferred;
                read(input)
            }}");
        let graph = registry(&[("provider", provider), ("consumer", &consumer)]);
        let module = graph.get_by_path("consumer").unwrap();
        let mut checked = TypeChecker::with_minimal_context();
        checked.register_builtins();
        checked.set_current_module_path("consumer");
        checked.set_module_registry_direct(graph);
        checked.register_stdlib_types_for_module(&module.ast);
        let mut errors = checked.prepare_module_declarations(&module.ast);
        checked.with_module_declarations(&module.ast, |checked| {
            for item in &module.ast.items {
                if let Err(error) = checked.check_item(item) { errors.push(error); }
            }
        });
        errors.extend(checked.take_deferred_errors());
        let errors: verum_common::List<_> = errors.iter().chain(checked.diagnostic_sources()).collect();
        if accepts {
            assert!(errors.is_empty(), "{receiver}: {errors:?}");
            let site = "value.read()";
            for (offset, _) in consumer.match_indices(site) {
                let span = verum_ast::Span::new(offset as u32, (offset + site.len()) as u32, module.file_id);
                assert!(matches!(checked.type_registry.lookup_call_target(span),
                    Some(Type::Function { property_requirement, .. }) if !property_requirement.may_be_async()));
            }
        } else {
            let unresolved = errors.iter().any(|error| matches!(error, verum_types::TypeError::Mismatch {
                expected, actual, span,
            } if expected.contains("excludes {Async}") && actual.contains("unrestricted")
                && &consumer[span.start as usize..span.end as usize] == "|value| value.read()"));
            let refused_dispatch = errors.iter().any(|error| match error {
                verum_types::TypeError::AmbiguousMethod { .. } => receiver == "Ambiguous",
                verum_types::TypeError::MethodNotFound { .. } => receiver == "MeasuredOf<Bool>",
                verum_types::TypeError::OtherWithCodeSpanned { code, msg, .. } => receiver == "MeasuredOf<Bool>"
                    && code.as_str() == "E405" && msg.contains("Bool: provider::ScalarTag"),
                _ => false,
            });
            assert!(unresolved || refused_dispatch, "{receiver}: {errors:?}");
        }
    }
}

fn check_callback_client(graph: ModuleRegistry) -> (TypeChecker, verum_common::List<verum_types::TypeError>) {
    let module = graph.get_by_path("client").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("client");
    checker.set_module_registry_direct(graph);
    checker.register_stdlib_types_for_module(&module.ast);
    let mut errors = checker.prepare_module_declarations(&module.ast);
    checker.with_module_declarations(&module.ast, |checker| {
        for item in &module.ast.items {
            if let Err(error) = checker.check_item(item) { errors.push(error); }
        }
    });
    errors.extend(checker.take_deferred_errors());
    (checker, errors)
}

#[test]
fn consuming_calls_share_verified_lexical_preparation_and_preserve_rejection() {
    let client = "mount provider.{Parcel, route}; fn relay<T>(p: Parcel<T>) -> Parcel<T> { route(p) }";
    for (labels, depth, broken, should_pass) in [
        (330, 7, false, true),
        (330, 7, true, false),
        (4097, 1, false, false),
    ] {
        let mut provider = Text::from("public type Parcel<T> is { value: T };\n");
        for index in 0..labels {
            provider.push_str(&format!("const LABEL{index}: Int = {index};\n"));
        }
        let leaf = if broken { "false" } else { "p" };
        provider.push_str(&format!("fn step0<T>(p: Parcel<T>) -> Parcel<T> {{ {leaf} }}\n"));
        for index in 1..=depth {
            let previous = index - 1;
            provider.push_str(&format!(
                "fn step{index}<T>(p: Parcel<T>) -> Parcel<T> {{ step{previous}(p) }}\n"
            ));
        }
        provider.push_str(&format!("public fn route<T>(p: Parcel<T>) -> Parcel<T> {{ step{depth}(p) }}"));
        let (checker, errors) = check_callback_client(registry(&[("provider", &provider), ("client", client)]));
        let diagnostics: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources())
            .map(verum_types::TypeError::to_diagnostic)
            .chain(checker.diagnostics().iter().filter(|d| d.is_error()).cloned())
            .collect();
        assert_eq!(diagnostics.is_empty(), should_pass, "depth {depth}, broken {broken}: {diagnostics:?}");
        let exhausted = diagnostics.iter()
            .any(|d| d.message().contains("too many pending consuming declarations"));
        assert_eq!(exhausted, labels > 4096, "depth {depth}, broken {broken}: {diagnostics:?}");
    }
}

#[test]
fn private_callback_alias_checks_capture_cleanup_at_installation() {
    let provider = r#"
        @sync_cleanup
        type Handler is fn(Int);
        public fn install(action: Handler) { action(7); }
    "#;
    for (cleanup, accepts) in [
        ("self.value = self.value + 1;", true),
        ("later();", false),
        (r#"@intrinsic("GPU_SET_DEVICE", 1);"#, false),
    ] {
        for statement in [
            "install(move |v: Int| { let x = token.value + v; });",
            "let callback: fn(Int) = move |v: Int| { let x = token.value + v; }; install(callback);",
        ] {
            let client = format!(r#"
                mount provider.install;
                mount core.base.protocols.Drop;
                type Token is {{ value: Int }};
                async fn later() {{}}
                implement Drop for Token {{ fn drop(&mut self) {{ {cleanup} }} }}
                fn sample() {{ let token = Token {{ value: 3 }}; {statement} }}
            "#);
            let graph = registry(&[
                ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
                ("provider", provider),
                ("client", &client),
            ]);
            let (checker, errors) = check_callback_client(graph);
            let all: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
            if accepts {
                assert!(all.is_empty(), "{client}: {all:?}");
            } else {
                assert!(all.iter().any(|error| matches!(error,
                    verum_types::TypeError::OtherWithCodeSpanned { code, msg, .. }
                        if code.as_str() == "E400" && msg.contains("cleanup")
                )), "{client}: {all:?}");
            }
        }
    }
}

#[test]
fn erased_callbacks_cannot_recover_a_cleanup_contract_by_cast_or_forwarding() {
    for (statement, accepts) in [
        ("install(plain);", true),
        ("install(owner);", true),
        ("install(given);", false),
        ("let mut f: fn(Int) = plain; f = given; install(f);", false),
        ("let forward: fn(fn(Int)) = install; forward(given);", false),
        ("let forward: fn(Handler) = install; forward(given);", false),
        ("install(given as Handler);", false),
        ("unsafe { let raw = 7 as &unsafe mut Handler; install(*raw); }", false),
        ("install(if true { owner } else { given });", false),
        ("install(|x: Int| { later(); });", false),
    ] {
        let client = format!(r#"
            mount provider.install;
            @sync_cleanup
            type Handler is fn(Int);
            fn plain(x: Int) {{}}
            async fn later() {{}}
            fn sample(given: fn(Int), owner: Handler) {{ {statement} }}
        "#);
        let (checker, errors) = check_callback_client(registry(&[
            ("provider", "@sync_cleanup type Handler is fn(Int); public fn install(f: Handler) { f(1); }"),
            ("client", &client),
        ]));
        let all: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
        assert_eq!(all.is_empty(), accepts, "{client}: {all:?}");
    }
}

fn assert_callback_check(graph: ModuleRegistry, accepts: bool, case: &str) {
    let (checker, errors) = check_callback_client(graph);
    let errors: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    if accepts {
        assert!(errors.is_empty(), "{case}: {errors:?}");
    } else {
        assert!(errors.iter().any(|error| matches!(error, verum_types::TypeError::Mismatch {
            expected, actual, ..
        } if expected.contains("excludes {Async}") && actual.contains("unrestricted"))), "{case}: {errors:?}");
    }
}

#[test]
fn pointer_slot_wrappers_preserve_the_synchrony_of_every_selected_call() {
    for (extra, accepts) in [("", true), ("pause_here();", false)] {
        let provider = format!(r#"
            @intrinsic("ctx_slot_get_pointer") fn read_slot(slot: Int) -> &unsafe Byte;
            @intrinsic("ctx_slot_set_pointer") fn write_slot(slot: Int, ptr: &unsafe Byte) -> Int;
            async fn pause_here() {{}}
            public fn transfer(src: Int, dst: Int) -> Int {{
                let ptr = read_slot(src);
                {extra}
                write_slot(dst, ptr)
            }}
        "#);
        let client = "mount provider.transfer;
            fn verify() { let action: fn(Int, Int) -> Int = transfer; }";
        assert_callback_check(registry(&[("provider", &provider), ("client", client)]), accepts, &provider);
    }
}

#[test]
fn callback_bounds_follow_the_selected_entropy_and_fixed_endian_operations() {
    for (provider, signature, accepts) in [
        (r#"public fn run()->UInt64 { @intrinsic("random_u64") }"#,
            "fn()->UInt64", true),
        (r#"public fn run(n:Int)->[Byte;4] { @intrinsic("to_be_bytes_4",n) }"#,
            "fn(Int)->[Byte;4]", true),
        (r#"public fn run(n:Text)->[Byte;4] { @intrinsic("to_be_bytes_4",n) }"#,
            "fn(Text)->[Byte;4]", false),
        (r#"async fn wait() {} public fn run(n:Int)->[Byte;4] { wait(); @intrinsic("to_be_bytes_4",n) }"#,
            "fn(Int)->[Byte;4]", false),
    ] {
        let client = format!("mount provider.run; fn check() {{ let selected:{signature} = run; }}");
        assert_callback_check(registry(&[("provider", provider), ("client", &client)]), accepts, provider);
    }
}

#[test]
fn specialized_bounds_check_the_selected_protocol_member_body() {
    let provider = r#"
        public type Measure<K> is protocol { fn sample(&self, base:Int)->Int; };
        public type Other is protocol { fn sample(&self, base:Int)->Int; };
        public type Reading is { public n:Int };
        public type OnlyOther is { public n:Int };
        static mut OPEN: async fn(Int)->Int = suspend;
        async fn suspend(n:Int)->Int { n }
        implement Measure<Int> for Reading { fn sample(&self, base:Int)->Int { self.n + base } }
        implement Measure<Bool> for Reading { fn sample(&self, base:Int)->Int { unsafe { OPEN(base) } } }
        implement Other for Reading { fn sample(&self, base:Int)->Int { unsafe { OPEN(base) } } }
        implement Other for OnlyOther { fn sample(&self, base:Int)->Int { self.n + base } }
        public fn from_slice<T:Measure<Int>>(xs:&[T])->Int { xs[0].sample(5) }
        public fn from_bool<T:Measure<Bool>>(xs:&[T])->Int { xs[0].sample(5) }
        public fn from_other<T:Other>(xs:&[T])->Int { xs[0].sample(5) }
    "#;
    for (function, accepts) in [("from_slice", true), ("from_bool", false), ("from_other", false)] {
        let client = format!("mount provider.{{Reading,{function}}};
            fn check(xs:&[Reading])->Int {{
                let callback:fn()->Int = || {function}(xs);
                callback()
            }}");
        assert_callback_check(registry(&[("provider", provider), ("client", &client)]),
            accepts, function);
    }
    let erased = "mount provider.Measure;
        fn check(value:&dyn Measure<Int>)->Int {
            let callback:fn()->Int = || value.sample(5);
            callback()
        }";
    assert_callback_check(registry(&[("provider", provider), ("client", erased)]),
        false, "erased receiver");
    let open = "mount provider.Measure;
        fn check<T:Measure<Int>>(xs:&[T])->Int {
            let callback:fn()->Int = || xs[0].sample(5);
            callback()
        }";
    assert_callback_check(registry(&[("provider", provider), ("client", open)]),
        false, "unspecialized receiver");
    let wrong = "mount provider.{from_slice,OnlyOther};
        fn check(xs:&[OnlyOther])->Int { from_slice(xs) }";
    let (checker, errors) = check_callback_client(registry(&[("provider", provider), ("client", wrong)]));
    assert!(errors.iter().chain(checker.diagnostic_sources()).any(|error|
        error.to_string().contains("Measure")), "{errors:?}");
    let ambiguous = "mount provider.{Measure,Other};
        fn check<T:Measure<Int> + Other>(xs:&[T])->Int {xs[0].sample(5)}";
    let (checker, errors) = check_callback_client(registry(&[("provider", provider), ("client", ambiguous)]));
    assert!(errors.iter().chain(checker.diagnostic_sources()).any(|error|
        matches!(error, verum_types::TypeError::OtherWithCodeSpanned {code, msg, ..}
            if code.as_str() == "E405" && msg.contains("multiple protocol applications"))), "{errors:?}");
}

#[test]
fn a_selected_aggregate_method_must_remain_unique_on_the_closed_receiver() {
    let provider = r#"
        public type Aggregate<T> is { public value:T };
        public type Measure is protocol { fn sample(&self)->Int; };
        public type Alternative is protocol { fn sample(&self)->Int; };
        implement<T> Measure for Aggregate<T> { fn sample(&self)->Int { 73 } }
        implement Alternative for Aggregate<Bool> { fn sample(&self)->Int { 19 } }
        public fn from_aggregate<T>(value:&Aggregate<T>)->Int { value.sample() }
    "#;
    for (element, accepts) in [("Int", true), ("Bool", false)] {
        let client = format!("mount provider.{{Aggregate,from_aggregate}};
            fn check(value:&Aggregate<{element}>)->Int {{
                let callback:fn()->Int = || from_aggregate(value);
                callback()
            }}");
        assert_callback_check(registry(&[("provider", provider), ("client", &client)]),
            accepts, element);
    }
}

#[test]
fn named_constructor_callbacks_preserve_their_checked_dependencies() {
    let provider = "mount core.base.protocols.Drop;
        public type Counter is { n:Int };
        implement Counter { fn bump(&mut self) {self.n = self.n+1;} }
        type Boxed<T> is {value:T};
        implement<T> Boxed<T> {fn take(self)->T {self.value}}
        public fn owned(n:Int)->Int {let item=Boxed{value:n}; item.take()}
        type Guard is { step: async fn(Int)->Int, n:Int };
        implement Drop for Guard { fn drop(&mut self) { (self.step)(1); } }
        public fn hidden(n:Int)->Int {let guard=Guard{step:delayed,n}; make(n)}
        public fn local_only(n:Int)->Int {let guard=Guard{step:delayed,n}; n}
        public fn projected(n:Int)->Int {Guard{step:delayed,n}.n}
        public fn fixed_slot(n:Int)->Int {let mut c=Counter{n}; c.bump(); unsafe{FIXED(c.n)}}
        public fn open_slot(n:Int)->Int {let mut c=Counter{n}; c.bump(); unsafe{OPEN(c.n)}}
        fn write(n:Int) {let mut c=Counter{n}; c.bump();}
        fn report(n:Int) {write(n);}
        public fn twice(n:Int)->Int {report(n); n}
        public fn bounded(n:Int)->Int {let factor=if n>0 {n} else {1}; make(8/factor)}
        static mut FIXED:fn(Int)->Int = make;
        static mut OPEN:async fn(Int)->Int = delayed;
        public fn forwarded(n:Int)->Int {local_only(n)}
        public fn make(n:Int)->Int {let mut c=Counter{n}; c.bump(); c.n}
        public fn opaque(n:Int)->Int {@intrinsic(\"GPU_SET_DEVICE\",n)}
        public async fn delayed(n:Int)->Int {n}";
    for (body, accepts) in [
        ("let callback:fn(Int)->Int = build; callback(5)", true),
        ("let saved=build; let callback:fn(Int)->Int=saved; callback(5)", true),
        ("let callback:fn(Int)->Int = make; callback(5)", true),
        ("let callback:fn(Int)->Int = hidden; callback(5)", false),
        ("let callback:fn(Int)->Int = |n:Int| hidden(n); callback(5)", false),
        ("let callback:fn(Int)->Int=forwarded; callback(5)", false),
        ("let callback:fn(Int)->Int=|n:Int| forwarded(n); callback(5)", false),
        ("let callback:fn(Int)->Int=|n:Int| projected(n); callback(5)", false),
        ("let callback:fn(Int)->Int=fixed_slot; callback(5)", true),
        ("let callback:fn(Int)->Int=open_slot; callback(5)", false),
        ("let callback:fn(Int)->Int=twice; callback(5)", true),
        ("let callback:fn(Int)->Int=bounded; callback(5)", true),
        ("let callback:fn(Int)->Int=owned; callback(5)", true),
        ("let callback:fn(Int)->Int = opaque; callback(5)", false),
        ("let callback:fn(Int)->Int = delayed; callback(5)", false),
        ("let build=pending; let callback:fn(Int)->Int=build; callback(5)", false),
    ] {
        let consumer = format!("mount provider.{{make, hidden, forwarded, projected, fixed_slot, open_slot, twice, bounded, owned, opaque, delayed}};
            fn build(n:Int)->Int {{make(n)}} fn run(pending:async fn(Int)->Int)->Int {{{body}}}");
        let graph = registry(&[
            ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
            ("provider", provider), ("client", &consumer),
        ]);
        assert_callback_check(graph, accepts, body);
    }
}

#[test]
fn owned_iteration_checks_conversion_next_and_cursor_cleanup() {
    let protocols = "mount core.base.maybe.Maybe;
        public type Iterator is protocol { type Item; fn next(&mut self)->Maybe<Self.Item>; };
        public type IntoIterator is protocol { type Item; type IntoIter:Iterator<Item=Self.Item>;
            fn into_iter(self)->Self.IntoIter; };";
    for (conversion, advance, cleanup, component_cleanup, accepts) in [
        ("", "", "", "", true),
        ("opaque();", "", "", "", false),
        ("", "opaque();", "", "", false),
        ("", "", "opaque();", "", false),
        ("", "", "", "implement Drop for Element {fn drop(&mut self){opaque();}}", false),
        ("", "", "", "implement Drop for Stamp {fn drop(&mut self){opaque();}}", false),
    ] {
        let provider = format!(r#"mount core.base.iterator.{{Iterator,IntoIterator}};
            mount core.base.maybe.Maybe; mount core.base.protocols.Drop;
            type Items is {{ n:Int }}; type Cursor<T> is {{ n:Int, stamp:Stamp }};
            type Element is {{ n:Int }}; type Stamp is {{}}; {component_cleanup}
            fn opaque() {{ @intrinsic("GPU_SET_DEVICE",73); }}
            implement IntoIterator for Items {{
                type Item=Element; type IntoIter=Cursor<Element>;
                fn into_iter(self)->Cursor<Element> {{ {conversion} Cursor {{n:self.n,stamp:Stamp{{}}}} }}
            }}
            implement<T> Iterator for Cursor<T> {{
                type Item=T;
                fn next(&mut self)->Maybe<T> {{ {advance} self.n=0; Maybe.None }}
            }}
            implement<T> Drop for Cursor<T> {{ fn drop(&mut self) {{ {cleanup} }} }}
            public fn sum(n:Int)->Int {{ let input=Items{{n}}; let mut total=0;
                for item in input {{total=total+item.n;}} total }}"#);
        let client = "mount provider.sum; fn sample() {let op:fn(Int)->Int=sum;}";
        let graph = registry(&[
            ("core.base.maybe", "public type Maybe<T> is None | Some(T);"),
            ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
            ("core.base.iterator", protocols), ("provider", &provider), ("client", client),
        ]);
        assert_callback_check(graph, accepts, &format!("{conversion} / {advance} / {cleanup} / {component_cleanup}"));
    }
}

#[test]
fn callback_cleanup_checks_the_selected_affine_destructor_and_nested_owners() {
    for (step, accepts) in [
        ("self.n = self.n + 1;", true),
        ("opaque();", false),
        ("later();", false),
    ] {
        let provider = format!(r#"mount core.base.protocols.Drop;
            type affine Handle is {{n: Int}};
            implement Drop for Handle {{fn drop(&mut self) {{{step}}}}}
            type HandleAlias is Handle; type Packet is Data {{ public value:HandleAlias }} | Empty;
            fn opaque() {{ @intrinsic("GPU_SET_DEVICE", 1); }}
            async fn later() {{}}
            fn consume(owner:Packet)->Int {{ 7 }}
            fn create(n:Int)->Packet {{ Data{{value:Handle{{n}}}} }}
            public fn run(n:Int)->Int {{
                let direct = Data {{value:Handle{{n}}}};
                let request=create(n); consume(request)
            }}"#);
        let client = "mount provider.run; fn worker() { let callback:fn(Int)->Int=|n:Int| run(n); }";
        let graph = registry(&[
            ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
            ("provider", &provider), ("client", client),
        ]);
        assert_callback_check(graph, accepts, step);
    }
}


#[test]
fn a_tuple_protocol_method_keeps_its_body_without_a_returned_value_summary() {
    for (call, accepts) in [("", true), ("later();", false), ("opaque();", false)] {
        let provider = format!(r#"public type Measure is protocol {{fn number(&self)->Int;}};
            async fn later() {{}}
            fn opaque() {{ @intrinsic("GPU_SET_DEVICE", 1); }}
            implement Measure for (Int, Bool) {{
                fn number(&self)->Int {{
                    let (n, enabled) = *self;
                    let mut count = n;
                    while count > 2 {{ count = count - 1; }}
                    {call}
                    if enabled {{count}} else {{0}}
                }}
            }}"#);
        let client = "mount provider.Measure; fn request(value:(Int,Bool))->Int {value.number()}
            fn start() {let callback:fn((Int,Bool))->Int=|pair:(Int,Bool)| request(pair);}";
        assert_callback_check(registry(&[("provider", &provider), ("client", client)]), accepts, call);
    }
}

#[test]
fn nested_callback_evidence_checks_the_inner_selected_body() {
    for (cleanup, accepts) in [
        ("self.n = self.n + 1;", true),
        ("opaque();", false),
        ("later();", false),
    ] {
        let source = format!(r#"mount core.base.protocols.Drop;
            type affine Handle is {{ n: Int }};
            implement Drop for Handle {{ fn drop(&mut self) {{ {cleanup} }} }}
            fn opaque() {{ @intrinsic("GPU_SET_DEVICE", 1); }}
            async fn later() {{}}
            fn cleanup_value(n: Int) -> Int {{ let h = Handle {{ n }}; n }}
            fn invoke<F: fn(Int) -> Int>(f: F, n: Int) -> Int {{ f(n) }}
            public fn dispatch(n: Int) -> Int {{ invoke(|x: Int| cleanup_value(x), n) }}
            public fn named(n: Int) -> Int {{ invoke(cleanup_value, n) }}
            public fn captured(n: Int) -> Int {{ invoke(move |x: Int| n + cleanup_value(x), n) }}
            public fn mutable_cell(n: Int) -> Int {{
                let mut value = n; invoke(|x: Int| {{ value = x; value }}, n)
            }}
            public fn erased(op: fn(Int) -> Int) -> Int {{ invoke(op, 1) }}"#);
        for (target, parameter, authorized) in [
            ("dispatch", "Int", accepts), ("named", "Int", accepts), ("captured", "Int", accepts),
            ("mutable_cell", "Int", false), ("erased", "fn(Int)->Int", false),
        ] {
            let client = format!("mount provider.{target}; fn verify() {{ let task: fn({parameter})->Int = {target}; }}");
            let graph = registry(&[
                ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
                ("provider", &source), ("client", &client),
            ]);
            assert_callback_check(graph, authorized, &format!("{target} / {cleanup}"));
        }
    }
}

#[test]
fn moving_an_entire_affine_field_preserves_the_returned_destructor() {
    let provider = r#"mount core.base.protocols.Drop;
        public type affine Guard is { n:Int };
        implement Drop for Guard { fn drop(&mut self) { @intrinsic("GPU_SET_DEVICE", 42); } }
        public type Tagged<T> is { item:T };
        public type Pair<T> is { first:T, second:T };
        implement<T> Tagged<T> { public fn unwrap(self)->T { let Tagged { item } = self; item } }
        implement<T> Pair<T> { public fn left(self)->T { let Pair { first, second } = self; first } }"#;
    for (body, accepts) in [
        ("let task:fn(Tagged<Guard>)->Guard = |x| x.unwrap();", true),
        ("let task:fn(Pair<Guard>)->Guard = |x| x.left();", false),
        ("let task:fn(Tagged<Guard>)->Int = |x| { let discarded = x.unwrap(); 1 };", false),
    ] {
        let client = format!("mount provider.{{Guard, Tagged, Pair}}; fn verify() {{ {body} }}");
        let graph = registry(&[
            ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
            ("provider", provider), ("client", &client),
        ]);
        assert_callback_check(graph, accepts, body);
    }
}

#[test]
fn nested_sum_fields_retire_the_declared_owner() {
    for (cleanup, accepts) in [("", true), ("@intrinsic(\"GPU_SET_DEVICE\", 17);", false)] {
        for case in ["Named { public field: Slot<Int> }", "Single(Slot<Int>)", "Pair(Slot<Int>, Bool)"] {
            let provider = format!(r#"mount core.base.protocols.Drop;
                public type Slot<T> is Vacant | Occupied(T);
                implement<T> Drop for Slot<T> {{ fn drop(&mut self) {{ {cleanup} }} }}
                public type Packet is {case} | Closed;
                public fn retire(value:Packet)->Int {{ let stored = value; 7 }}"#);
            let client = "mount provider.{Packet, retire};
                fn verify() { let callback:fn(Packet)->Int = retire; }";
            let graph = registry(&[
                ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
                ("provider", &provider), ("client", client),
            ]);
            assert_callback_check(graph, accepts, &format!("{case} / {cleanup}"));
        }
    }
}

#[test]
fn inserting_the_prelude_checks_the_selected_neighbouring_function() {
    for (body, accepts) in [
        ("let step = n + 1; step", true),
        ("@intrinsic(\"syscall0\", n); n", true),
        ("@intrinsic(\"GPU_SET_DEVICE\", n); n", false),
    ] {
        let provider = format!("fn step(n:Int)->Int {{ {body} }}
            public fn dispatch(n:Int)->Int {{ let ticket = n; step(ticket) }}");
        let client = "mount provider.dispatch;
            fn verify() { let work:fn(Int)->Int = dispatch; }";
        assert_callback_check(registry(&[
            ("core.prelude", ""), ("provider", &provider), ("client", client),
        ]), accepts, body);
    }
}

#[test]
fn discarded_scalar_results_preserve_the_operation_and_operand_obligations() {
    let client = "mount provider.dispatch; fn verify() { let task: fn(Int)->Int = dispatch; }";
    for (body, accepts) in [
        ("@vbc(syscall1, n, n); n", true),
        (r#"let unused = @intrinsic("syscall0", n); n"#, true),
        (r#"let unused: Int = @intrinsic("GPU_SET_DEVICE", n); n"#, false),
        (r#"@intrinsic("syscall0", opaque(n)); n"#, false),
        (r#"@intrinsic("memcpy", n, n, n); n"#, true),
        (r#"@intrinsic("memset", n, opaque(n), n); n"#, false),
    ] {
        let provider = format!(r#"
            fn opaque(n:Int)->Int {{ @intrinsic("GPU_SET_DEVICE", n) }}
            public fn dispatch(n:Int)->Int {{ {body} }}"#);
        assert_callback_check(registry(&[("provider", &provider), ("client", client)]), accepts, body);
    }
}

#[test]
fn an_owned_recursive_element_preserves_every_reachable_destructor() {
    let protocols = "public type Drop is protocol { fn drop(&mut self); };";
    let lists = "public type List<T> is { count:Int };";
    for (declaration, target, cleanup, accepts) in [
        ("Tree is End(LeafValue) | Children(List<Tree>);", "Tree", "", true),
        ("Tree is End(LeafValue) | Children(List<Tree>);", "Tree", "@intrinsic(\"GPU_SET_DEVICE\", 17);", false),
        ("Tree is End(LeafValue) | Children(List<Tree>);", "Tree", "later();", false),
        ("Tree<T> is End(T) | Children(List<Tree<(T,T)>>);", "Tree<Int>", "", false),
    ] {
        let provider = format!("mount core.base.protocols.Drop; mount core.collections.list.List;
            public type LeafValue is {{ n:Int }};
            async fn later() {{}}
            implement Drop for LeafValue {{ fn drop(&mut self) {{ {cleanup} }} }}
            public type {declaration}
            public fn retire(tree:{target})->Int {{ let stored = tree; 7 }}");
        let client = format!("mount provider.{{Tree, retire}};
            fn verify() {{ let task:fn({target})->Int = retire; }}");
        let graph = registry(&[
            ("core.base.protocols", protocols), ("core.collections.list", lists),
            ("provider", &provider), ("client", &client),
        ]);
        assert_callback_check(graph, accepts, &format!("{declaration} / {cleanup}"));
    }
    let graph = registry(&[
        ("provider", "public type Tree is End | More(Tree);"),
        ("client", "mount provider.Tree; fn verify(tree:Tree) {}"),
    ]);
    let (checker, errors) = check_callback_client(graph);
    assert!(errors.iter().chain(checker.diagnostic_sources()).any(|error|
        matches!(error, verum_types::TypeError::TypeCycle { .. })));
}

#[test]
fn parenthesized_temporaries_retain_the_selected_cleanup() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    let client = "mount provider.inspect; fn select() { let callback:fn(Int)->Int = inspect; }";
    for (drop_body, accepts) in [("", true), ("@intrinsic(\"GPU_SET_DEVICE\", self.n);", false)] {
        for value in ["Ticket{n}", "(Ticket{n})", "((Ticket{n}))"] {
            let provider = format!("mount core.base.protocols.Drop;
                type Ticket is {{ n:Int }};
                implement Ticket {{ fn read(&self)->Int {{ self.n }} }}
                implement Drop for Ticket {{ fn drop(&mut self) {{ {drop_body} }} }}
                public fn inspect(n:Int)->Int {{ {value}.read() }}");
            assert_callback_check(registry(&[("core.base.protocols", protocol), ("provider", &provider),
                ("client", client)]), accepts, &provider);
        }
    }

    let provider = "public fn advance(p:*mut Int, n:Int)->*const Int {
        unsafe { ((p as *const Int)).offset(n) } }";
    let client = "mount provider.advance; fn select() {
        let callback:fn(*mut Int, Int)->*const Int = advance; }";
    assert_callback_check(registry(&[("provider", provider), ("client", client)]), true, provider);
}

#[test]
fn a_temporary_receiver_transfers_an_affine_field_to_its_consumer() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    for (name, output, accepted) in [
        ("into_ticket", "Ticket", true),
        ("inspect", "Int", false),
        ("discard", "Int", false),
        ("alternate", "Ticket", false),
        ("discard_after_transfer", "Int", false),
    ] {
        let provider = format!("mount core.base.protocols.Drop;
            public type affine Ticket is {{ n: Int }};
            async fn suspend() {{}}
            implement Drop for Ticket {{ fn drop(&mut self) {{ suspend(); }} }}
            type Packet is {{ ticket: Ticket }};
            implement Packet {{
                fn into_ticket(self) -> Ticket {{ let Packet {{ ticket }} = self; ticket }}
                fn inspect(&self) -> Int {{ self.ticket.n }}
                fn discard(self) -> Int {{ self.ticket.n }}
                fn alternate(self) -> Ticket {{
                    if self.ticket.n == 0 {{ return Ticket {{ n: 1 }}; }}
                    let Packet {{ ticket }} = self; ticket
                }}
                fn discard_after_transfer(self) -> Int {{ let ticket = self.into_ticket(); ticket.n }}
            }}
            fn make() -> Packet {{ Packet {{ ticket: Ticket {{ n: 7 }} }} }}
            public fn run() -> {output} {{ ((make())).{name}() }}");
        let client = format!("mount provider.{{Ticket, run}};
            fn check() {{ let operation: fn() -> {output} = run; }}");
        assert_callback_check(registry(&[
            ("core.base.protocols", protocol), ("provider", &provider), ("client", &client),
        ]), accepted, name);
    }

    let protocols = "public type Drop is protocol { fn drop(&mut self); };
        public type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };";
    for (drop_body, accepted) in [("", true), ("suspend();", false)] {
        let provider = format!("mount core.base.protocols.{{Drop, Deref}};
            type Inner is {{ n: Int }};
            implement Inner {{ fn finish(self) -> Int {{ self.n }} }}
            type affine Marker is {{ n: Int }};
            async fn suspend() {{}}
            implement Drop for Marker {{ fn drop(&mut self) {{ {drop_body} }} }}
            type Envelope is {{ inner: Inner, marker: Marker }};
            implement Deref for Envelope {{
                type Target = Inner;
                fn deref(&self) -> &Inner {{ &self.inner }}
            }}
            fn make() -> Envelope {{ Envelope {{ inner: Inner {{ n: 5 }}, marker: Marker {{ n: 8 }} }} }}
            public fn run() -> Int {{ make().finish() }}");
        let client = "mount provider.run; fn check() { let operation: fn() -> Int = run; }";
        assert_callback_check(registry(&[
            ("core.base.protocols", protocols), ("provider", &provider), ("client", client),
        ]), accepted, "autoderef");
    }
}

#[test]
fn a_closure_can_pass_two_transferred_fields_to_its_callback() {
    let drop_protocol = "public type Drop is protocol { fn drop(&mut self); };";
    for (fields, take, destructor, sink, body, accepted) in [
        ("field: T", "let Packet { field } = self; field", "", "fn", "(*sink)(acc.take(), item.take())", true),
        ("field: T", "let Packet { field } = self; field", "", "async fn", "(*sink)(acc.take(), item.take())", false),
        ("field: T", "let Packet { field } = self; field", "", "fn", "acc.take()", false),
        ("field: T", "let Packet { field } = self; field", "", "fn", "(*sink)((return acc.take()), item.take())", false),
        ("field: T", "let Packet { field } = self; field",
            "implement<T> Drop for Packet<T> { fn drop(&mut self) { pause_here(); } }",
            "fn", "(*sink)(acc.take(), item.take())", false),
        ("field: T, other: T", "let Packet { field, other } = self; field", "", "fn",
            "(*sink)(acc.take(), item.take())", false),
    ] {
        let source = format!("mount core.base.protocols.Drop;
            type affine Packet<T> is {{ {fields} }};
            async fn pause_here() {{}}
            {destructor}
            implement<T> Packet<T> {{ fn take(self) -> T {{ {take} }} }}
            fn bind<A,R>(sink: &{sink}(R,A)->R) -> fn(Packet<R>,Packet<A>)->R {{
                move |acc:Packet<R>, item:Packet<A>| {{ {body} }}
            }}");
        assert_callback_check(registry(&[("core.base.protocols", drop_protocol), ("client", &source)]),
            accepted, &source);
    }
}


#[test]
fn a_matched_temporary_retires_only_the_payload_that_stays_in_the_callback() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    for (drop_body, can_retire) in [("", true), ("@intrinsic(\"GPU_SET_DEVICE\", self.n);", false), ("later();", false)] {
        let provider = format!("mount core.base.protocols.Drop;
            public type affine Ticket is {{ n:Int }};
            async fn later() {{}}
            implement Drop for Ticket {{ fn drop(&mut self) {{ {drop_body} }} }}
            public type Envelope is Sent(Ticket) | Empty;
            public type Pair is Packed {{ item:Ticket, n:Int }} | Empty;
            type Tickets is Both {{ first:Ticket, second:Ticket }} | Empty;
            public type Wrapper is {{ item:Ticket }};
            public type Parcel is Wrapped(Wrapper) | Empty;
            implement Wrapper {{
                fn from_ticket(item:Ticket)->Wrapper {{ Wrapper{{item}} }}
                fn replacement(item:Ticket)->Wrapper {{ Wrapper{{item:Ticket{{n:5}}}} }}
                fn observing(item:&Ticket)->Wrapper {{ Wrapper{{item:Ticket{{n:item.n}}}} }}
                fn asynchronous(item:Ticket)->Wrapper {{ later(); Wrapper{{item}} }}
            }}
            fn create(n:Int)->Envelope {{ Envelope.Sent(Ticket{{n}}) }}
            fn named(n:Int)->Pair {{ Pair.Packed{{item:Ticket{{n}},n}} }}
            fn pair(n:Int)->Tickets {{ Tickets.Both{{first:Ticket{{n}},second:Ticket{{n}}}} }}
            public fn discard(n:Int)->Int {{ match create(n) {{ Envelope.Sent(_) => 7, Envelope.Empty => 0 }} }}
            public fn named_discard(n:Int)->Int {{ match named(n) {{ Pair.Packed{{n, ..}} => n, Pair.Empty => 0 }} }}
            public fn forward(n:Int)->Ticket {{ match create(n) {{
                Envelope.Sent(item) => item, Envelope.Empty => Ticket{{n}} }} }}
            public fn named_forward(n:Int)->Ticket {{ match named(n) {{
                Pair.Packed{{item, ..}} => item, Pair.Empty => Ticket{{n}} }} }}
            public fn leave_sibling(n:Int)->Ticket {{ match pair(n) {{
                Tickets.Both{{first, ..}} => first, Tickets.Empty => Ticket{{n}} }} }}
            public fn shadowed(n:Int)->Ticket {{ match create(n) {{
                Envelope.Sent(item) => {{ let item=Ticket{{n}}; item }}, Envelope.Empty => Ticket{{n}} }} }}
            public fn enclose(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => Parcel.Wrapped(Wrapper{{item}}), Envelope.Empty => Parcel.Empty }} }}
            public fn named_enclose(n:Int)->Parcel {{ match named(n) {{
                Pair.Packed{{item, ..}} => Parcel.Wrapped(Wrapper{{item}}), Pair.Empty => Parcel.Empty }} }}
            public fn via_associated(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => Parcel.Wrapped(Wrapper.from_ticket(item)), Envelope.Empty => Parcel.Empty }} }}
            public fn wrap_ticket(item:Ticket)->Wrapper {{ Wrapper{{item}} }}
            public fn discard_wrapper(item:Ticket)->Int {{ let wrapped=Wrapper.from_ticket(item); 5 }}
            public fn via_associated_one(n:Int)->Parcel {{ match pair(n) {{
                Tickets.Both{{first, ..}} => Parcel.Wrapped(Wrapper.from_ticket(first)), Tickets.Empty => Parcel.Empty }} }}
            public fn via_replacement(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => Parcel.Wrapped(Wrapper.replacement(item)), Envelope.Empty => Parcel.Empty }} }}
            public fn via_observation(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => Parcel.Wrapped(Wrapper.observing(&item)), Envelope.Empty => Parcel.Empty }} }}
            public fn via_async(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => Parcel.Wrapped(Wrapper.asynchronous(item)), Envelope.Empty => Parcel.Empty }} }}
            public fn enclose_one(n:Int)->Parcel {{ match pair(n) {{
                Tickets.Both{{first, ..}} => Parcel.Wrapped(Wrapper{{item:first}}), Tickets.Empty => Parcel.Empty }} }}
            public fn replace_before_wrapping(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => {{ let item=Ticket{{n}}; Parcel.Wrapped(Wrapper{{item}}) }}, Envelope.Empty => Parcel.Empty }} }}
            fn observe(_: &Ticket)->Parcel {{ Parcel.Empty }}
            public fn observe_payload(n:Int)->Parcel {{ match create(n) {{
                Envelope.Sent(item) => observe(&item), Envelope.Empty => Parcel.Empty }} }}
            public fn borrowed(input:&Envelope)->Int {{ match input {{ Envelope.Sent(_) => 7, Envelope.Empty => 0 }} }}");
        for (name, arg, result, valid) in [
            ("discard", "Int", "Int", can_retire), ("named_discard", "Int", "Int", can_retire),
            ("forward", "Int", "Ticket", true), ("named_forward", "Int", "Ticket", true),
            ("leave_sibling", "Int", "Ticket", can_retire), ("shadowed", "Int", "Ticket", can_retire),
            ("enclose", "Int", "Parcel", true), ("named_enclose", "Int", "Parcel", true),
            ("via_associated", "Int", "Parcel", true), ("via_associated_one", "Int", "Parcel", can_retire),
            ("wrap_ticket", "Ticket", "Wrapper", true), ("discard_wrapper", "Ticket", "Int", can_retire),
            ("via_replacement", "Int", "Parcel", can_retire), ("via_observation", "Int", "Parcel", can_retire),
            ("via_async", "Int", "Parcel", false),
            ("enclose_one", "Int", "Parcel", can_retire), ("replace_before_wrapping", "Int", "Parcel", can_retire),
            ("observe_payload", "Int", "Parcel", can_retire),
            ("borrowed", "&Envelope", "Int", true),
        ] {
            let client = format!("mount provider.{{Ticket,Envelope,Wrapper,Parcel,{name}}};
                fn request() {{ let selected:fn({arg})->{result}={name}; }}");
            assert_callback_check(registry(&[("core.base.protocols", protocol), ("provider", &provider),
                ("client", &client)]), valid, &format!("{name} / {drop_body}"));
        }
    }
}

#[test]
fn returning_a_copy_of_a_callback_table_keeps_its_captures_alive() {
    let provider = r#"mount core.base.protocols.Drop;
        public type Table is { call:fn(Int)->Int };
        public type Receiver is { tag:Int, table:Table };
        public type Custom is { table:Table };
        implement Drop for Custom { fn drop(&mut self) { @intrinsic("GPU_SET_DEVICE", 17); } }
        public type Owned is { custom:Custom };
        public fn store(tag:Int, input:Table)->Receiver { Receiver{tag,table:input} }
        public fn discard(input:Table)->Int { let gone=store(1,input); 7 }
        public fn discard_original(input:Custom)->Owned { Owned{custom:input} }
        public fn unused(input:Custom)->Int { 7 }
        public fn generic<T>(input:T)->Int { 7 }
        public fn identity<T>(input:T)->T { input }
        fn scalar(n:Int)->Int { n }
        public fn indirect()->Int { unused(Custom{table:Table{call:scalar}}) }
        public fn other(tag:Int, input:Table, replacement:Table)->Receiver { Receiver{tag,table:replacement} }"#;
    for (name, args, result, valid) in [
        ("store", "Int,Table", "Receiver", true),
        ("discard", "Table", "Int", false),
        ("discard_original", "Custom", "Owned", false),
        ("unused", "Custom", "Int", false),
        ("generic", "Custom", "Int", false),
        ("generic", "Int", "Int", true),
        ("identity", "Custom", "Custom", true),
        ("indirect", "", "Int", false),
        ("other", "Int,Table,Table", "Receiver", false),
    ] {
        let request = format!("fn request() {{ let selected:fn({args})->{result}={name}; }}");
        let client = format!("mount provider.{{Table,Receiver,Custom,Owned,{name}}}; {request}");
        let protocols = "public type Drop is protocol { fn drop(&mut self); };";
        assert_callback_check(registry(&[
            ("core.base.protocols", protocols),
            ("provider", provider), ("client", &client),
        ]), valid, &format!("imported {name}"));
        for local in [format!("{provider} {request}"), format!("{request} {provider}")] {
            assert_callback_check(registry(&[
                ("core.base.protocols", protocols), ("client", &local),
            ]), valid, &format!("local {name}"));
        }
    }
}

#[test]
fn closure_invocations_retire_their_own_parameters() {
    let protocols = "public type Drop is protocol { fn drop(&mut self); };";
    for (drop_body, can_drop) in [("", true), ("later();", false), ("@intrinsic(\"GPU_SET_DEVICE\", 17);", false)] {
        let provider = format!("mount core.base.protocols.Drop;
            public type Owner is {{ public n:Int }};
            public type Stored is {{ public value:Owner }};
            async fn later() {{}}
            implement Drop for Owner {{ fn drop(&mut self) {{ {drop_body} }} }}");
        for (body, valid) in [
            ("let selected:fn(Owner)->Int = |input| 7;", can_drop),
            ("let work = |input:Owner| 7; let selected:fn(Owner)->Int=work;", can_drop),
            ("let selected:fn(Owner)->Stored = |input| Stored{value:input};", can_drop),
            ("let selected:fn(Owner)->Owner = |input| input;", true),
            ("let selected:fn(&Owner)->Int = |input| input.n;", true),
        ] {
            let client = format!("mount provider.{{Owner,Stored}}; fn verify() {{ {body} }}");
            assert_callback_check(registry(&[("core.base.protocols", protocols),
                ("provider", &provider), ("client", &client)]), valid, &format!("{drop_body} / {body}"));
        }
    }
}

#[test]
fn returned_affine_tuple_element_keeps_its_cleanup_with_the_caller() {
    let protocols = "public type Drop is protocol { fn drop(&mut self); };";
    let provider = r#"mount core.base.protocols.Drop;
        public type affine Ticket is { number:Int };
        public type Copyable is { number:Int };
        async fn later() -> Int { 4 }
        implement Drop for Ticket { fn drop(&mut self) { later(); } }
        implement Drop for Copyable { fn drop(&mut self) { later(); } }
        public fn tag(ticket:Ticket)->(Ticket,Int) { (ticket,7) }
        public fn generic_tag<T>(item:T)->(T,Int) { (item,7) }
        public fn reverse(ticket:Ticket)->(Bool,Ticket) { (true,ticket) }
        public fn drop_other(ticket:Ticket,other:Ticket)->(Ticket,Int) { (ticket,7) }
        public fn copy_input(input:Copyable)->(Copyable,Int) { (input,7) }
        public fn replace_input(ticket:Ticket)->(Ticket,Int) { let ticket=Ticket{number:8}; (ticket,7) }
        public fn discard(ticket:Ticket)->Int { let left=tag(ticket); 9 }
        public fn awaiting(ticket:Ticket)->(Ticket,Int) { (ticket,later()) }"#;
    for (name, signature, accepts) in [
        ("tag", "fn(Ticket)->(Ticket,Int)", true),
        ("generic_tag", "fn(Ticket)->(Ticket,Int)", true),
        ("generic_tag", "fn(Copyable)->(Copyable,Int)", false),
        ("reverse", "fn(Ticket)->(Bool,Ticket)", true),
        ("drop_other", "fn(Ticket,Ticket)->(Ticket,Int)", false),
        ("copy_input", "fn(Copyable)->(Copyable,Int)", false),
        ("replace_input", "fn(Ticket)->(Ticket,Int)", false),
        ("discard", "fn(Ticket)->Int", false),
        ("awaiting", "fn(Ticket)->(Ticket,Int)", false),
    ] {
        let client = format!("mount provider.{{Ticket,Copyable,{name}}};
            fn choose() {{ let selected:{signature} = {name}; }}");
        assert_callback_check(registry(&[("core.base.protocols", protocols),
            ("provider", provider), ("client", &client)]), accepts, name);
    }
    for (body, accepts) in [
        ("let selected:fn(Ticket)->(Ticket,Int)=|ticket:Ticket| (ticket,7);", true),
        ("let selected:fn(Ticket,Ticket)->(Ticket,Int)=|a:Ticket,b:Ticket| (b,7);", false),
        ("let selected:fn(Copyable)->(Copyable,Int)=|value:Copyable| (value,7);", false),
    ] {
        let client = format!("mount provider.{{Ticket,Copyable}}; fn choose() {{ {body} }}");
        assert_callback_check(registry(&[("core.base.protocols", protocols),
            ("provider", provider), ("client", &client)]), accepts, body);
    }
}

#[test]
fn a_raw_store_transfers_its_affine_input_and_keeps_other_cleanup() {
    let protocols = "public type Drop is protocol { fn drop(&mut self); };";
    let provider = r#"mount core.base.protocols.Drop;
        public type affine Ticket is { number:Int };
        public type Copied is { number:Int };
        async fn later() {}
        implement Drop for Ticket { fn drop(&mut self) { later(); } }
        implement Drop for Copied { fn drop(&mut self) { later(); } }
        unsafe fn raw<T>(slot:*mut T, value:T) { @intrinsic("ptr_write", slot, value) }
        unsafe fn volatile<T>(slot:*mut T, value:T) { @intrinsic("ptr_write_volatile", slot, value) }
        public fn store_word(slot:*mut Int, value:Int) { unsafe { raw(slot,value); } }
        public fn store_ticket(slot:*mut Ticket, value:Ticket) { unsafe { raw(slot,value); } }
        public fn volatile_ticket(slot:*mut Ticket, value:Ticket) { unsafe { volatile(slot,value); } }
        public fn store_copied(slot:*mut Copied, value:Copied) { unsafe { raw(slot,value); } }
        public fn ignore_ticket(slot:*mut Int, value:Ticket) { unsafe { raw(slot,7); } }"#;
    for (name, signature, accepts) in [
        ("store_word", "fn(*mut Int,Int)", true),
        ("store_ticket", "fn(*mut Ticket,Ticket)", true),
        ("volatile_ticket", "fn(*mut Ticket,Ticket)", true),
        ("store_copied", "fn(*mut Copied,Copied)", false),
        ("ignore_ticket", "fn(*mut Int,Ticket)", false),
    ] {
        let client = format!("mount provider.{{Ticket,Copied,{name}}};
            fn choose() {{ let selected: {signature} = {name}; }}");
        assert_callback_check(registry(&[("core.base.protocols", protocols),
            ("provider", provider), ("client", &client)]), accepts, name);
    }
}

#[test]
fn shared_owned_fields_register_every_reachable_destructor() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    for (body, accepts) in [("", true), ("later();", false)] {
        let mut source = format!(
            "mount core.base.protocols.Drop;
             public type Layer0 is {{ value: Int }};
             async fn later() {{}}
             implement Drop for Layer0 {{ fn drop(&mut self) {{ {body} }} }}"
        );
        for level in 1..=15 {
            let child = level - 1;
            source.push_str(&format!(
                "public type Layer{level} is {{ left: Layer{child}, right: Layer{child} }};"
            ));
        }
        source.push_str("public fn retire(value: Layer15) -> Int { let root = value; 7 }");
        let client = "mount provider.{Layer15, retire};
            fn select_it() { let chosen: fn(Layer15) -> Int = retire; }";
        assert_callback_check(
            registry(&[("core.base.protocols", protocol), ("provider", &source), ("client", client)]),
            accepts,
            body,
        );
    }
}

#[test]
fn a_mounted_implementation_can_determine_its_element_from_a_concrete_member() {
    let provider = r#"
        public type Wrapped<T> is Empty | Full(T);
        public type Supply is protocol { type Produced; };
        public type Other is protocol { type Produced; };
        public type Read is protocol { type Element; fn convert(&self, x:Self.Element)->Self.Element; };
        public type Layer<S> is { cargo:S };
        implement<T,S:Supply<Produced=Wrapped<(T,Int)>>> Read for Layer<S> {
            type Element=T;
            fn convert(&self,x:T)->T { x }
        }
    "#;
    for (bindings, accepted) in [
        ("implement Supply for Token { type Produced=Wrapped<(Int,Int)>; }", true),
        ("implement Supply for Token { type Produced=Wrapped<(Bool,Int)>; }", false),
        ("implement Supply for Token { type Produced=Wrapped<(Int,Bool)>; }", false),
        ("implement Other for Token { type Produced=Wrapped<(Int,Int)>; }", false),
    ] {
        let client = format!(r#"
            mount provider.{{Wrapped,Supply,Other,Read,Layer}};
            type Token is ();
            {bindings}
            fn check(value:&Layer<Token>)->Int {{ value.convert(73) }}
        "#);
        let (checker, errors) = check_callback_client(registry(&[("provider",provider),("client",&client)]));
        let diagnostics: verum_common::List<_> = errors.iter()
            .chain(checker.diagnostic_sources())
            .map(verum_types::TypeError::to_diagnostic)
            .chain(checker.diagnostics().iter().filter(|diagnostic| diagnostic.is_error()).cloned())
            .collect();
        assert_eq!(diagnostics.is_empty(), accepted, "{bindings}: {diagnostics:?}");
    }
}

#[test]
fn a_valid_consuming_proof_cannot_authorize_another_body_with_the_same_span() {
    let source = "
        type Package<T> is { value:T };
        fn use_good<T>(p:Package<T>)->Package<T> { good(p) }
        fn use_bad<T>(p:Package<T>)->Package<T> { wrong(p) }
        fn use_good_again<T>(p:Package<T>)->Package<T> { good(p) }
        fn good<T>(p:Package<T>)->Package<T> { p }
        fn wrong<T>(p:Package<T>)->Package<T> { false }
    ";
    let mut module = VerumParser::new().parse_module_str(source, FileId::new(8)).unwrap();
    let repeated = verum_ast::Span::new(0, 0, FileId::new(8));
    for item in &mut module.items {
        if let ItemKind::Function(function) = &mut item.kind
            && matches!(function.name.as_str(), "good" | "wrong")
        {
            function.span = repeated;
        }
    }
    let mut clients = module.clone();
    clients.items.retain(|item| matches!(&item.kind, ItemKind::Function(function) if function.name.as_str().starts_with("use_")));
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("owner");
    let mut checks = verum_common::List::new();
    let declarations = checker.with_prepared_module(&module, |checker| {
        checks = checker.check_prepared_module_bodies(&clients);
    });
    assert!(declarations.is_empty(), "{declarations:?}");
    checks.extend(checker.take_deferred_errors());
    let errors: verum_common::List<_> = checks.iter().chain(checker.diagnostic_sources()).collect();
    let bad = source.find("false").unwrap() as u32;
    assert!(errors.iter().any(|e| matches!(e, verum_types::TypeError::Mismatch { actual, span, .. } if actual.as_str() == "Bool" && span.start == bad)), "{errors:?}");
    for good in source.match_indices("good(p)").map(|(offset, _)| offset as u32) {
        assert!(!errors.iter().any(|e| e.span().start == good), "{errors:?}");
    }
}

#[test]
fn consuming_proofs_end_with_the_module_body_pass_that_observed_the_source() {
    let nominal = "public type Parcel<T> is {value:T};";
    let dependency = "mount parcels.Parcel; public fn give<T>(p:Parcel<T>)->Parcel<T> { p }";
    let module_text = "mount parcels.Parcel; mount foreign.give;
        fn local<T>(p:Parcel<T>)->Parcel<T>{give(p)}
        fn first<T>(p:Parcel<T>)->Parcel<T>{local(p)}
        fn second<T>(p:Parcel<T>)->Parcel<T>{local(p)}";
    let bad = dependency.replace("{ p }", "{ 1 }");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("consumer");
    let mut errors = verum_common::List::new();
    let module = VerumParser::new().parse_module_str(module_text, FileId::new(14)).unwrap();
    let graph = registry(&[("parcels", nominal), ("foreign", dependency)]);
    checker.set_module_registry_direct(graph);
    let declarations = checker.with_prepared_module(&module, |checker| {
        let passed = checker.check_prepared_module_bodies(&module);
        assert!(passed.is_empty() && checker.take_deferred_errors().is_empty()
            && checker.diagnostic_sources().is_empty(), "{passed:?}");
        checker.set_module_registry_direct(registry(&[("parcels", nominal), ("foreign", &bad)]));
        errors = checker.check_prepared_module_bodies(&module);
    });
    assert!(declarations.is_empty(), "{declarations:?}");
    errors.extend(checker.take_deferred_errors());
    let errors: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    assert!(errors.iter().any(|e| matches!(e.to_diagnostic().code(), Some("E312" | "E400"))), "{errors:?}");
}

#[test]
fn the_selected_builtin_assertion_does_not_suspend_or_hide_calls_in_its_arguments() {
    for (client, accepts) in [
        ("fn local() { assert(true); } fn client_fn() { let check: fn() = local; }", true),
        ("fn client_fn() { let check: fn() = || assert(false); }", true),
        ("fn client_fn(assert: async fn(Bool)) { let check: fn() = || assert(true); }", false),
        ("fn client_fn(probe: async fn() -> Bool) { let check: fn() = || assert(probe()); }", false),
    ] {
        assert_callback_check(registry(&[("client", client)]), accepts, client);
    }
}

#[test]
fn scalar_comparison_assertions_require_the_selected_builtin_and_synchronous_operands() {
    for (client, accepts) in [
        ("fn client_fn() { let check: fn(&Int) = |n:&Int| { assert_eq(*n, 42); }; }", true),
        ("fn client_fn() { let check: fn(Bool) = |n:Bool| { assert_ne(n, false); }; }", true),
        ("fn client_fn(assert_eq: async fn(Int, Int)) { let check: fn() = || assert_eq(7, 7); }", false),
        ("fn client_fn(probe: async fn() -> Int) { let check: fn() = || assert_ne(probe(), 7); }", false),
        ("type Token is { value: Int }; fn client_fn() { let check: fn(Token, Token) = |x:Token, y:Token| { assert_eq(x, y); }; }", false),
    ] {
        assert_callback_check(registry(&[("client", client)]), accepts, client);
    }
}

#[test]
fn immutable_callable_uses_retain_their_own_capture_cleanup() {
    for (cleanup, synchronous) in [
        ("self.line = self.line + 1;", true),
        ("pending_cleanup();", false),
        ("@intrinsic(\"GPU_SET_DEVICE\", 1);", false),
    ] {
        for body in [
            "consume(move |i: Int| marker.line + i)",
            "let action = move |i: Int| marker.line + i; consume(action)",
            "let action: fn(Int) -> Int = move |i: Int| marker.line + i; consume(action)",
            "let action = move |i: Int| marker.line + i; let alias = action; consume(alias)",
            "let action = move |i: Int| marker.line + i; let action = action; consume(action)",
            "let a = |n: Int| n; let b = move |i: Int| marker.line + i; consume(a) + consume(b)",
            "let b = |n: Int| n; let a = move |i: Int| marker.line + i; consume(a) + consume(b)",
            "let action = |i: Int| i; let action = move |i: Int| marker.line + i; consume(action)",
            "let action = move |i: Int| marker.line + i; consume(action) + consume(action)",
        ] {
            let provider = format!(
                r#"
                mount core.base.protocols.Drop;
                async fn pending_cleanup() {{}}
                type Marker is {{ line: Int }};
                implement Drop for Marker {{ fn drop(&mut self) {{ {cleanup} }} }}
                fn consume(handler: fn(Int) -> Int) -> Int {{ handler(7) }}
                public fn run(line: Int) -> Int {{
                    let marker = Marker {{ line }};
                    {body}
                }}
            "#
            );
            let graph = registry(&[
                (
                    "core.base.protocols",
                    "public type Drop is protocol { fn drop(&mut self); };",
                ),
                ("provider", &provider),
                (
                    "client",
                    "mount provider.run; fn check() { let required: fn(Int) -> Int = run; }",
                ),
            ]);
            assert_callback_check(graph, synchronous, &format!("{cleanup} / {body}"));
        }
    }
}

#[test]
fn indirect_or_mutable_bindings_cannot_borrow_an_environment_proof() {
    for (input, body) in [
        (
            "Int",
            "let mut action = move |n: Int| n + value; consume(action)",
        ),
        (
            "Int",
            "let mut counter = value; let action = |n: Int| { counter = n; counter }; consume(action)",
        ),
        (
            "Int",
            "let action = if value == 0 { |i: Int| i } else { |j: Int| j + 1 }; consume(action)",
        ),
        (
            "fn(Int) -> Int",
            "let action = |n: Int| n; let action = value; consume(action)",
        ),
        ("fn(Int) -> Int", "let action = value; consume(action)"),
    ] {
        let provider = format!(
            "fn consume(handler: fn(Int) -> Int) -> Int {{ handler(7) }}
            public fn run(value: {input}) -> Int {{ {body} }}"
        );
        let client =
            format!("mount provider.run; fn check() {{ let required: fn({input}) -> Int = run; }}");
        assert_callback_check(
            registry(&[("provider", &provider), ("client", &client)]),
            false,
            body,
        );
    }
}

#[test]
fn snapshots_preserve_the_generic_sum_owner_and_its_payload_obligations() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    let client = "mount provider.sample; fn check() { let required: fn(Int) -> Int = sample; }";
    for (payload, cleanup, accepts) in [
        ("Int", "", true),
        ("&fn(Int) -> Int", "", true),
        ("fn(Int) -> Int", "", false),
        ("Token", "self.line = self.line + 1;", true),
        ("Token", "pending_cleanup();", false),
        ("Token", r#"@intrinsic("GPU_SET_DEVICE", 1);"#, false),
    ] {
        for (modifier, read) in [("", "STORED"), ("mut ", "unsafe { STORED }")] {
            let provider = format!(r#"
                mount core.base.protocols.Drop;
                type Entry<T> is Empty | Full(T);
                type Token is {{ line: Int }};
                async fn pending_cleanup() {{}}
                implement Drop for Token {{ fn drop(&mut self) {{ {cleanup} }} }}
                static {modifier}STORED: Entry<{payload}> = Entry.Empty;
                public fn sample(line: Int) -> Int {{
                    let snapshot = {read};
                    line
                }}
            "#);
            let graph = registry(&[
                ("core.base.protocols", protocol),
                ("provider", &provider),
                ("client", client),
            ]);
            assert_callback_check(graph, accepts, &provider);
        }
    }
}

#[test]
fn synchronous_invocation_does_not_authorize_retiring_an_erased_environment() {
    let provider = r#"
        public type Owner is { callback: fn(Int) -> Int };
        public fn borrow(handler: &fn(Int) -> Int) -> Int { (*handler)(7) }
        public fn forward(handler: fn(Int) -> Int) -> fn(Int) -> Int { handler }
        public fn invoke(handler: fn(Int) -> Int) -> Int { handler(7) }
        public fn discard(handler: fn(Int) -> Int) -> Int { 7 }
        public fn transfer(owner: Owner) -> Owner { owner }
        public fn release(owner: Owner) -> Int { 7 }
    "#;
    for (target, signature, accepts) in [
        ("borrow", "fn(&fn(Int) -> Int) -> Int", true),
        ("forward", "fn(fn(Int) -> Int) -> fn(Int) -> Int", true),
        ("invoke", "fn(fn(Int) -> Int) -> Int", false),
        ("discard", "fn(fn(Int) -> Int) -> Int", false),
        ("transfer", "fn(Owner) -> Owner", true),
        ("release", "fn(Owner) -> Int", false),
    ] {
        let client = format!(
            "mount provider.{{Owner, {target}}}; fn check() {{ let required: {signature} = {target}; }}"
        );
        let graph = registry(&[("provider", provider), ("client", &client)]);
        assert_callback_check(graph, accepts, target);
    }
}

#[test]
fn retiring_a_fresh_slot_requires_the_selected_installation_and_all_its_captures() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    let client = "mount provider.run;
        fn check() { let required: fn(Int) -> Int = run; }";
    let synchronous = "self.line = self.line + 1;";
    for (cleanup, prefix, installed, returned, binding, accepted) in [
        (synchronous, "", "slot", "slot", "owner", true),
        (synchronous, "", "slot", "slot", "_", true),
        ("pending_cleanup();", "", "slot", "slot", "owner", false),
        (r#"@intrinsic("GPU_SET_DEVICE", 1);"#, "", "slot", "slot", "owner", false),
        (synchronous, "", "slot", "slot", "mut owner", false),
        (synchronous, "", "other", "other", "owner", false),
        (synchronous, "", "other", "slot", "owner", false),
        (synchronous, "", "slot", "other", "owner", false),
        (synchronous, "let value = value;", "slot", "slot", "owner", false),
        (synchronous, "let flag = if true { return Heap { ptr: other }; } else { false };", "slot", "slot", "owner", false),
    ] {
        let memory = format!(r#"
            @opaque
            public type affine Heap<T> is {{ ptr: &unsafe mut T }};
            implement<T> Heap<T> {{
                public fn store(value: T) -> Heap<T> {{
                    let other = 8192 as &unsafe mut T;
                    {prefix}
                    let slot = 4096 as &unsafe mut T;
                    unsafe {{ @intrinsic("heap_slot_init", {installed}, value); }}
                    Heap {{ ptr: {returned} }}
                }}
            }}
        "#);
        let provider = format!(r#"
            mount core.base.protocols.Drop;
            mount core.base.memory.Heap;
            async fn pending_cleanup() {{}}
            type Token is {{ line: Int }};
            implement Drop for Token {{ fn drop(&mut self) {{ {cleanup} }} }}
            public fn run(line: Int) -> Int {{
                let token = Token {{ line }};
                let action: fn(Int) -> Int = move |index: Int| token.line + index;
                let {binding} = Heap.store(action);
                7
            }}
        "#);
        let graph = registry(&[
            ("core.base.protocols", protocol), ("core.base.memory", &memory),
            ("provider", &provider), ("client", client),
        ]);
        assert_callback_check(graph, accepted, &format!("{cleanup} / {prefix} / {installed} / {returned} / {binding}"));
    }
}

#[test]
fn explicit_slot_retirement_tracks_the_selected_owner_not_the_consumer_name() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    let client = "mount provider.run; fn check() { let required: fn(Int) -> Int = run; }";
    let sync = "self.line = self.line + 1;";
    let local = "let owner = Heap.store(action); consume(owner);";
    let direct = "consume(Heap.store(action));";
    for (cleanup, program, sink, returned, accepts) in [
        (sync, local, "", "slot", true),
        (sync, direct, "", "slot", true),
        (sync, "let owner = Heap.store(action); consume(owner); pending_cleanup();", "", "slot", false),
        (sync, "let owner = Heap.store(action); let owner = foreign(); consume(owner);", "", "slot", false),
        (sync, "let owner = Heap.store(action); { let owner = foreign(); consume(owner); };", "", "slot", false),
        ("pending_cleanup();", local, "", "slot", false),
        ("pending_cleanup();", direct, "", "slot", false),
        (r#"@intrinsic("GPU_SET_DEVICE", 1);"#, local, "", "slot", false),
        (sync, direct, "pending_cleanup();", "slot", false),
        (sync, local, "pending_cleanup();", "slot", false),
        (sync, local, "", "other", false),
        (sync, direct, "", "other", false),
        (sync, "let mut owner = Heap.store(action); consume(owner);", "", "slot", false),
        (sync, "let owner = Heap.store(action); consume(foreign());", "", "slot", false),
        (sync, "let owner = Heap.store(action); let moved = foreign(); consume(moved);", "", "slot", false),
        (sync, "consume(Heap.store(action)); consume(foreign());", "", "slot", false),
        (sync, "consume(foreign()); consume(Heap.store(action));", "", "slot", false),
    ] {
        let memory = format!(r#"
            @opaque
            public type affine Heap<T> is {{ ptr: &unsafe mut T }};
            implement<T> Heap<T> {{
                public fn store(value: T) -> Heap<T> {{
                    let other = 8192 as &unsafe mut T;
                    let slot = 4096 as &unsafe mut T;
                    unsafe {{ @intrinsic("heap_slot_init", slot, value); }}
                    Heap {{ ptr: {returned} }}
                }}
            }}
        "#);
        let provider = format!(r#"
            mount core.base.protocols.Drop;
            mount core.base.memory.Heap;
            async fn pending_cleanup() {{}}
            fn consume<T>(value: T) {{ {sink} }}
            fn foreign() -> Heap<fn(Int) -> Int> {{
                Heap {{ ptr: 12288 as &unsafe mut fn(Int) -> Int }}
            }}
            type Token is {{ line: Int }};
            implement Drop for Token {{ fn drop(&mut self) {{ {cleanup} }} }}
            public fn run(line: Int) -> Int {{
                let token = Token {{ line }};
                let action: fn(Int) -> Int = move |index: Int| token.line + index;
                {program}
                7
            }}
        "#);
        let graph = registry(&[
            ("core.base.protocols", protocol), ("core.base.memory", &memory),
            ("provider", &provider), ("client", client),
        ]);
        assert_callback_check(graph, accepts, &format!("{program} / {cleanup} / {sink} / {returned}"));
    }
}

#[test]
fn generic_cleanup_uses_the_declaring_scope_of_each_value_argument() {
    let protocol = "public type Drop is protocol { fn drop(&mut self); };";
    let client = "mount provider.run; fn check() { let required: fn(Int) -> Int = run; }";
    for (visibility, action, cleanup, sink, accepted) in [
        ("", "retire(slot, line);", "", "", true),
        ("public", "retire(line, slot);", "", "", true),
        ("", "retire(line, slot);", "self.line = self.line + 1;", "", true),
        ("", "retire(slot, line);", "later();", "", false),
        ("", "retire(line, slot);", r#"@intrinsic("GPU_SET_DEVICE", 1);"#, "", false),
        ("", "retire(slot, line);", "", "wait_for_value();", false),
        ("", "retire(slot, line); retire(line, pending);", "", "", false),
        ("", "retire(pending, slot);", "", "", false),
    ] {
        let endpoint = format!(r#"
            type Slot is {{ line: Int }};
            async fn wait_for_value() {{}}
            public fn retire<A, B>(first: A, second: B) {{ {sink} }}
        "#);
        let late = if action.contains("pending") {
            "let pending = Pending { line };"
        } else {
            ""
        };
        let provider = format!(r#"
            mount core.base.protocols.Drop;
            mount endpoint.retire;
            async fn later() {{}}
            type Token is {{ line: Int }};
            implement Drop for Token {{ fn drop(&mut self) {{ {cleanup} }} }}
            {visibility} type Slot is {{ token: Token }};
            type Pending is {{ line: Int }};
            implement Drop for Pending {{ fn drop(&mut self) {{ later(); }} }}
            public fn run(line: Int) -> Int {{
                let slot = Slot {{ token: Token {{ line }} }};
                {late}
                {action}
                7
            }}
        "#);
        let graph = registry(&[
            ("core.base.protocols", protocol), ("endpoint", &endpoint),
            ("provider", &provider), ("client", client),
        ]);
        assert_callback_check(graph, accepted, &format!("{visibility} / {action} / {cleanup} / {sink}"));
    }
}

#[test]
fn a_result_variable_cannot_supply_a_capture_cleanup_contract() {
    let provider = "@sync_cleanup type Handler is fn(Int); public fn install(f: Handler) { f(1); }";
    for (definition, statement, accepts) in [
        ("", "install(transmute(given));", false),
        ("", r#"install(@intrinsic("transmute", given));"#, false),
        ("", "let action = transmute(given); install(action);", false),
        ("", "install(transmute<fn(Int), Handler>(given));", false),
        ("fn make(v: fn(Int)) -> Handler { unsafe { transmute(v) } }", "install(make(given));", false),
        (r#"fn make<T>(v: fn(Int)) -> T { unsafe { @intrinsic("transmute", v) } }"#,
            "install(make<Handler>(given));", false),
        ("fn pass(v: Handler) -> Handler { v }", "install(pass(plain));", true),
        ("fn pass<T>(v: T) -> T { v }", "install(pass(owner));", true),
        ("fn pass<T>(v: T) -> T { v }", "install(pass<Handler>(plain));", true),
        ("fn pass<T>(v: T) -> T { v }", "install(pass(pass(owner)));", true),
    ] {
        let client = format!(r#"
            mount provider.install;
            @sync_cleanup type Handler is fn(Int);
            fn transmute<S,D>(value: S) -> D {{ @intrinsic("transmute", value) }}
            fn plain(x: Int) {{}}
            {definition}
            fn sample(given: fn(Int), owner: Handler) {{ unsafe {{ {statement} }} }}
        "#);
        let (checker, errors) = check_callback_client(registry(&[
            ("provider", provider),
            ("client", &client),
        ]));
        let all: verum_common::List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
        if accepts {
            assert!(all.is_empty(), "{client}: {all:?}");
        } else {
            assert!(all.iter().any(|error| matches!(error,
                verum_types::TypeError::OtherWithCodeSpanned { code, msg, .. }
                    if code.as_str() == "E400" && msg.contains("result type alone")
            )), "{client}: {all:?}");
        }
    }
}
