//! T5399: a mounted declaration needs the selected VBC operation as evidence.
use std::sync::Arc;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata, module_projection::project_modules};

#[test]
fn scalar_transfer_requires_matching_archive_evidence() {
    let mut metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    check(&mut metadata);
}

// The source contract for installing a handler is stronger than its
// non-async function type. Invocation and final capture cleanup both matter,
// even when the caller installs it through the archived declaration.
fn check_handler_installation(errors: impl Fn(&str) -> List<Text>) {
    let accept = |source: &str| {
        let got = errors(source);
        assert!(got.is_empty(), "{source}: {got:?}");
    };
    let reject = |source: &str| {
        let got = errors(source);
        assert!(
            got.iter().any(|error| error.starts_with("E400 ")
                && error.contains("synchronous invocation")
                && error.contains("cleanup of every capture")),
            "{source}: {got:?}"
        );
    };
    let plain = r#"
        mount core.sys.init.{SysInitPanicInfo, set_panic_handler};
        fn plain(event: &SysInitPanicInfo) {}
        fn install(given: fn(&SysInitPanicInfo)) {
            unsafe { set_panic_handler(plain); }
        }
    "#;
    accept(plain);
    reject(&plain.replace("set_panic_handler(plain)", "set_panic_handler(given)"));

    // Keep the callback body and signature identical. Only the cleanup of
    // its captured ticket changes, and the last owner may be the snapshot.
    let captured = r#"
        mount core.sys.init.{SysInitPanicInfo, set_panic_handler};
        mount core.base.protocols.Drop;
        type Ticket is { count: Int };
        async fn later() {}
        implement Drop for Ticket {
            fn drop(&mut self) { self.count = self.count + 1; }
        }
        fn install() {
            let ticket = Ticket { count: 1 };
            let action: fn(&SysInitPanicInfo) = move |event| { let saved = ticket.count; };
            unsafe { set_panic_handler(action); }
        }
    "#;
    accept(captured);
    let delayed = captured.replace("self.count = self.count + 1;", "later();");
    reject(&delayed);
    accept(&delayed.replace("unsafe { set_panic_handler(action); }", ""));
}

fn check(metadata: &mut Arc<CoreMetadata>) {
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    let errors = |metadata: &Arc<CoreMetadata>, source: &str| {
        let mut program = Parser::new(source).parse_module().unwrap();
        let mut checker = TypeChecker::new_with_core(metadata.clone());
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&program);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut program);
        let mut errors = List::new();
        let setup = checker.with_prepared_module(&program, |checker| {
            errors.extend(checker.check_prepared_module_bodies(&program));
        });
        errors.extend(setup);
        errors.extend(checker.take_deferred_errors());
        errors
            .iter()
            .chain(checker.diagnostic_sources())
            .map(|e| format!("{} {e}", e.to_diagnostic().code().unwrap_or("unclassified")).into())
            .collect::<List<Text>>()
    };
    let mount = "mount core.intrinsics.conversion.bitcast as cast_bits;";
    let valid = format!("{mount} fn convert(x:Float32)->UInt32 {{ unsafe {{ cast_bits(x) }} }}");
    let got = errors(metadata, &valid);
    assert!(got.is_empty(), "{got:?}");
    let inferred = format!("{mount} fn convert(x:Int32)->UInt64 {{ unsafe {{ cast_bits(x) }} }}");
    let explicit = "fn convert(x:UInt64)->Float32 { unsafe { core.intrinsics.conversion.bitcast<UInt64,Float32>(x) } }";
    let renamed =
        "mount core.intrinsics.memory.transmute as bits; fn convert(x:Int32)->UInt64 { bits(x) }";
    let mounted =
        "mount core.intrinsics.memory.transmute; fn convert(x:Float)->UInt64 { transmute(x) }";
    let got = errors(metadata, mounted);
    assert!(got.is_empty(), "{got:?}");
    for source in [
        "mount core.intrinsics.runtime.cbgr.cbgr_allocate; fn allocate() -> Int { cbgr_allocate(8, 8) }",
        "mount core.intrinsics.memory.ptr_add; fn advance(p:*const Byte) -> *const Byte { ptr_add(p, 1) }",
    ] {
        let got = errors(metadata, source);
        assert!(
            got.iter().any(|e| e.starts_with("E707 ")),
            "{source}: {got:?}"
        );
    }
    for source in [inferred.as_str(), explicit, renamed] {
        let got = errors(metadata, source);
        assert!(
            got.iter()
                .any(|e| e.starts_with("E0444 ") && e.contains("equal scalar widths")),
            "{source}: {got:?}"
        );
    }
    let pointer =
        "mount core.intrinsics.memory.transmute; fn convert(x:&Int)->Int { transmute(x) }";
    let got = errors(metadata, pointer);
    assert!(
        got.iter()
            .any(|e| e.starts_with("E0444 ") && e.contains("numeric scalars")),
        "{got:?}"
    );
    let got = errors(metadata, "fn convert(x:UInt64)->Float { transmute(x) }");
    assert!(
        got.iter().any(|e| e.contains("transmute")),
        "a bare name has no representation authority: {got:?}"
    );
    check_handler_installation(|source| errors(metadata, source));
    // The public function can run an installed handler. A bare matching
    // name, a detached sidecar or a non-async function type is insufficient.
    let callback = r#"
        fn check() {
            let action: fn(Int) -> Int = |x: Int| -> Int {
                if x > 0 { x } else { panic("missing") }
            };
        }
    "#;
    let control = callback.replace("panic(\"missing\")", "0");
    let got = errors(metadata, &control);
    assert!(got.is_empty(), "{got:?}");
    let chain =
        "core.base.panic.panic -> core.base.panic.panic_at -> core.base.panic.notify_panic_handler";
    let got = errors(metadata, callback);
    assert!(
        got.iter()
            .any(|error| error.starts_with("E400 ") && error.contains(chain)),
        "{got:?}"
    );
    let opaque = callback.replace("check()", "check(panic: async fn(Text) -> Int)");
    let got = errors(metadata, &opaque);
    assert!(
        got.iter().any(|error| error.starts_with("E400 "))
            && got.iter().all(|err| !err.contains(chain)),
        "{got:?}"
    );
    let archive = Arc::make_mut(metadata).runtime_archive.take().unwrap();
    let got = errors(metadata, callback);
    assert!(
        got.iter().any(|error| error.starts_with("E400 "))
            && got.iter().all(|err| !err.contains(chain)),
        "{got:?}"
    );
    Arc::make_mut(metadata).bind_runtime_archive(archive);
    // Only the concrete numeric operation can discharge this call.
    // A shadowed callback or an asynchronous input is still observable.
    let read = r#"
        mount core.base.maybe.Maybe;
        mount core.context.provider.{get_context as read_slot, has_context, ScopedProvider};
        fn consume() -> Int {
            let sp = ScopedProvider.new(61, 73);
            sp.run(fn() -> Int {
                if !has_context(61) { return 0; }
                let current: Maybe<Int> = read_slot(61);
                match current { Maybe.Some(n) => n, Maybe.None => 0, }
            })
        }
    "#;
    let typed = r#"
        mount core.base.maybe.Maybe;
        mount core.context.provider.get_context;
        fn consume() {
            let action: fn() -> Maybe<Int> = || get_context<Int>(61);
        }
    "#;
    // A second record can be constructed inside a synchronous callback.
    // This does not establish a bound for a nested callback invocation.
    let nested = r#"
        mount core.context.provider.ScopedProvider;
        fn consume() -> Int {
            let outer = ScopedProvider.new(62, 4242);
            outer.run(fn() -> Int {
                let inner = ScopedProvider.new(62, -77);
                73
            })
        }
    "#;
    for source in [read, typed, nested] {
        let got = errors(metadata, source);
        assert!(got.is_empty(), "{source}: {got:?}");
    }
    let reject = |metadata: &Arc<CoreMetadata>, source: &str| {
        let got = errors(metadata, source);
        assert!(
            got.iter().any(|e| e.starts_with("E400 ")),
            "{source}: {got:?}"
        );
    };
    reject(metadata, &nested.replace("-77", r#""owned""#));
    for arguments in ["slot(), -77", "62, slot()"] {
        reject(
            metadata,
            &nested
                .replace("consume()", "consume(slot: async fn() -> Int)")
                .replace("62, -77", arguments),
        );
    }
    // Keep the selected source signature intact. Reassigning the first
    // argument's ABI row cannot borrow the proof for the old input order.
    let constructor = Text::from("core.context.provider.ScopedProvider.new");
    let row = &mut Arc::make_mut(metadata)
        .functions
        .get_mut(&constructor)
        .unwrap()
        .params[0];
    let saved = std::mem::replace(&mut row.name, "wrong_binding".into());
    reject(metadata, nested);
    Arc::make_mut(metadata)
        .functions
        .get_mut(&constructor)
        .unwrap()
        .params[0]
        .name = saved;
    let got = errors(metadata, nested);
    assert!(got.is_empty(), "{got:?}");
    for ty in ["Float32", "Text"] {
        reject(metadata, &typed.replace("<Int>", &format!("<{ty}>")));
    }
    reject(
        metadata,
        &typed
            .replace("consume()", "consume(slot: async fn() -> Int)")
            .replace("(61)", "(slot())"),
    );
    // The callback never calls the predicate directly. Its receipt is
    // nevertheless necessary on the right-hand side of the archived &&.
    let presence = metadata
        .functions
        .get(&Text::from("core.context.provider.has_context"))
        .unwrap();
    let span = presence.source_signature.as_ref().unwrap().span;
    let owner = presence
        .origin_module_path
        .as_ref()
        .unwrap_or(&presence.module_path);
    let site = (owner.clone(), span.file_id.raw(), span.start, span.end);
    let proof = Arc::make_mut(metadata)
        .synchronous_bodies
        .remove(&site)
        .expect("the presence query needs an independent synchronous body");
    reject(metadata, typed);
    Arc::make_mut(metadata)
        .synchronous_bodies
        .insert(site, proof);
    let got = errors(metadata, typed);
    assert!(got.is_empty(), "{got:?}");
    let target = Text::from("core.intrinsics.memory.transmute");
    let original = Arc::make_mut(metadata)
        .functions
        .get_mut(&target)
        .unwrap()
        .source_signature
        .take()
        .unwrap();
    reject(metadata, typed);
    // A declaration at precisely the same span cannot borrow the body
    // selected for a different header.
    let mut substituted = original.clone();
    Arc::make_mut(&mut substituted).is_async = true;
    Arc::make_mut(metadata)
        .functions
        .get_mut(&target)
        .unwrap()
        .source_signature = Some(substituted);
    reject(metadata, typed);
    Arc::make_mut(metadata)
        .functions
        .get_mut(&target)
        .unwrap()
        .source_signature = Some(original);
    let loader = Arc::make_mut(metadata).runtime_archive.take().unwrap();
    reject(metadata, nested);
    reject(metadata, typed);
    Arc::make_mut(metadata).bind_runtime_archive(loader);
    let got = errors(metadata, typed);
    assert!(got.is_empty(), "{got:?}");

    // Retaining the exact same declaration and loader cannot compensate for
    // a different member inventory. The sidecar alone proves no operation.
    let inventory = &mut Arc::make_mut(metadata).receiver_projection_members;
    inventory[0].1 ^= 1;
    reject(metadata, nested);
    reject(metadata, typed);
    for source in [inferred.as_str(), renamed, pointer] {
        let got = errors(metadata, source);
        assert!(got.is_empty(), "{source}: {got:?}");
    }
}
