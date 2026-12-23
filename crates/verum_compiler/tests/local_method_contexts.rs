//! The unused-context lint must resolve the owner as well as the method.
use verum_common::{List, Text};
use verum_compiler::phases::context_validation::ContextValidationPhase;
use verum_fast_parser::Parser;

fn unused(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("valid Verum");
    ContextValidationPhase::with_undefined_allowed()
        .validate_module_public(&module)
        .expect("valid context declarations")
        .iter()
        .map(|diagnostic| diagnostic.message().to_string())
        .filter(|message| {
            message.contains("Context 'ComputeDevice'") && message.contains("never used")
        })
        .map(Text::from)
        .collect()
}

#[test]
fn tensor_factories_forward_compute_device_only_through_device_current() {
    let source = include_str!("../../../core/math/tensor.vr");
    let original = unused(source);
    let changed = unused(&source.replace("Device.current()", "Other.current()"));
    for name in ["zeros", "ones", "full", "from_list", "randn", "rand"] {
        let suffix = format!("function '{name}'");
        let count =
            |messages: &List<Text>| messages.iter().filter(|msg| msg.ends_with(&suffix)).count();
        assert_eq!(count(&original), 0, "{name}: {original:?}");
        assert_eq!(count(&changed), 1, "{name}: {changed:?}");
    }
}

#[test]
fn self_calls_in_generic_implementations_keep_their_receiver() {
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type Router<T> is { item: T };
        implement<T> Router<T> {
            fn choose(&self, n: Int) -> Int using [ComputeDevice] { ComputeDevice.device() + n }
            fn route(&self) -> Int using [ComputeDevice] { self.choose(1) }
            fn current() -> Int using [ComputeDevice] { ComputeDevice.device() }
            fn fallback() -> Int using [ComputeDevice] { Self.current() }
        }";
    assert!(unused(source).is_empty());
    for wrong in ["self.choose()", "Self.choose(1)", "other.choose(1)"] {
        let found = unused(&source.replace("self.choose(1)", wrong));
        assert_eq!(found.len(), 1, "{wrong}: {found:?}");
        assert!(found[0].ends_with("function 'route'"));
    }
}

#[test]
fn ambiguous_or_shadowed_methods_do_not_hide_warnings() {
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type Device is { id: Int };
        implement Device {
            fn current() -> Int using [ComputeDevice] { ComputeDevice.device() }
        }";
    for caller in [
        "fn probe<Device>() -> Int using [ComputeDevice] { Device.current() }",
        "fn probe(Device: Int) -> Int using [ComputeDevice] { Device.current() }",
        "fn probe() -> Int using [ComputeDevice] { let Device = 1; Device.current() }",
        "implement Device { fn current(n: Int) -> Int { n } }
         fn probe() -> Int using [ComputeDevice] { Device.current() }",
        "implement Device { fn detached() -> Int using [!ComputeDevice] { 0 } }
         fn probe() -> Int using [ComputeDevice] { Device.detached() }",
        "type Other is { id: Int };
         implement Other { fn current() -> Int { 0 } }
         fn probe() -> Int using [ComputeDevice] { Other.current() }",
    ] {
        let found = unused(&format!("{source} {caller}"));
        assert_eq!(found.len(), 1, "{caller}: {found:?}");
        assert!(found[0].ends_with("function 'probe'"));
    }
}

fn source_registry(providers: &[(&str, &str)]) -> verum_modules::ModuleRegistry {
    use verum_modules::{
        ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
        resolve_specific_reexport_kinds,
    };
    let mut registry = ModuleRegistry::new();
    for &(path, code) in providers {
        let module = Parser::new(code).parse_module().unwrap();
        let file = module.file_id;
        let mut info = ModuleInfo::new(
            registry.allocate_id(),
            ModulePath::from_str(path),
            module,
            file,
            code.into(),
        );
        info.exports = extract_exports_from_module(&info.ast, info.id, &info.path).unwrap();
        registry.register(info);
    }
    resolve_specific_reexport_kinds(&mut registry).unwrap();
    registry
}

fn mounted_unused(providers: &[(&str, &str)], source: &str) -> List<Text> {
    let registry = source_registry(providers);
    let module = Parser::new(source).parse_module().unwrap();
    let owner = verum_vbc::codegen::VbcCodegen::resolve_full_module_path(&module, "app.main")
        .unwrap_or_else(|| "app.main".into());
    ContextValidationPhase::new()
        .with_mounts(&module, &owner, &registry, |_, _| false)
        .validate_module_public(&module)
        .expect("valid context declarations")
        .iter()
        .map(|d| d.message().to_string())
        .filter(|message| message.contains("never used"))
        .map(Text::from)
        .collect()
}

#[test]
fn qualified_public_reexport_forwards_the_defining_context() {
    let service = "mount app.time.Clock; public fn read() -> Int using [Clock] { Clock.now() }";
    let facade = "public type Marker is (); public mount .inner.{read as tick};";
    let clock = "public context Clock { fn now() -> Int; }";
    let source = "mount app.time.Clock as Timer; mount app.services.Marker;
        fn stamp() -> Int using [Timer] { app.services.tick() }";
    let check = |source: &str, facade: &str, service: &str| {
        mounted_unused(
            &[
                ("app.time", clock),
                ("app.other", clock),
                ("app.services", facade),
                ("app.services.inner", service),
                ("app.services.second", service),
            ],
            source,
        )
    };
    let found = check(source, facade, service);
    assert!(found.is_empty(), "{found:?}");
    for changed in [
        source.replace("app.services.tick()", "app.services.read()"),
        source.replace("app.services.tick()", "other.services.tick()"),
        source.replace("app.services.tick()", "app.services.tick(1)"),
        source.replace("fn stamp()", "fn stamp(app: Int)"),
        source.replace("app.services.tick()", "let app = 1; app.services.tick()"),
        source.replace("app.time.Clock", "app.other.Clock"),
        source.replace("fn stamp", "mount app.other.Clock as app; fn stamp"),
        source.replace("fn stamp", "mount other as app; fn stamp"),
        source.replace("app.services.Marker", "app.services.Missing"),
        source.replace("app.services.Marker", "app.services.*"),
    ] {
        assert_eq!(check(&changed, facade, service).len(), 1, "{changed}");
    }
    for changed in [
        facade.replace("public mount", "mount"),
        facade.replace(".inner.{read as tick}", "app.services.{tick}"),
        format!("{facade} public mount .second.{{read as tick}};"),
    ] {
        assert_eq!(check(source, &changed, service).len(), 1, "{changed}");
    }
    let cyclic = "public mount app.services.{tick as read};";
    assert_eq!(check(source, facade, cyclic).len(), 1);
    let private = service.replace("public fn", "fn");
    assert_eq!(check(source, facade, &private).len(), 1);
}

#[test]
fn redis_cache_adapter_uses_the_public_client_reexport() {
    let check = |client: &str, source: &str| {
        mounted_unused(
            &[
                ("core.redis", include_str!("../../../core/redis/mod.vr")),
                ("core.redis.client", client),
                (
                    "core.context.standard",
                    include_str!("../../../core/context/standard.vr"),
                ),
                (
                    "core.collections.slice",
                    include_str!("../../../core/collections/slice.vr"),
                ),
            ],
            source,
        )
    };
    let client = include_str!("../../../core/redis/client.vr");
    let adapter = include_str!("../../../core/cache/adapters/redis.vr");
    let found = check(client, adapter);
    assert!(found.is_empty(), "{found:?}");

    // The real factory needs no Logger. Keep the public facade fixed and
    // vary the defining client to distinguish forwarding from a name match.
    let probe = "
        mount core.redis.RedisClient;
        mount core.context.standard.Logger;
        async fn probe(url: &Text) using [Logger] {
            let _ = core.redis.connect_url(url).await;
        }";
    let logging_client = r#"
        module core.redis.client;
        mount core.context.standard.Logger;
        public type RedisClient is ();
        public async fn connect_url(url: &Text) using [Logger] {
            Logger.info("Connecting");
        }"#;
    let found = check(logging_client, probe);
    assert!(found.is_empty(), "{found:?}");
    let wrong_owner = probe.replace("core.redis.connect_url", "other.redis.connect_url");
    for found in [check(client, probe), check(logging_client, &wrong_owner)] {
        assert_eq!(found.len(), 1, "{found:?}");
        assert!(found[0].contains("Context 'Logger'") && found[0].ends_with("function 'probe'"));
    }
}

#[test]
fn qualified_reexport_compares_the_entire_module_path() {
    let providers = [
        ("app.time", "public context Clock { fn now() -> Int; }"),
        (
            "app.time.backend",
            "mount app.time.Clock; public fn read() -> Int using [Clock] { Clock.now() }",
        ),
        (
            "services",
            "public type Short is (); public mount app.time.backend.{read as tick};",
        ),
        (
            "app.api.v1.services",
            "public type Long is (); public mount app.time.backend.{read as tick, read as current};",
        ),
    ];
    let source = "mount app.time.Clock; mount services.Short; mount app.api.v1.services.Long;
        fn short() -> Int using [Clock] { services.tick() }
        fn long() -> Int using [Clock] { app.api.v1.services.tick() }
        fn second() -> Int using [Clock] { app.api.v1.services.current() }";
    let found = mounted_unused(&providers, source);
    assert!(found.is_empty(), "{found:?}");
    for changed in [
        "app.api.v2.services",
        "api.v1.services",
        "my.app.api.v1.services",
        "services",
    ] {
        let changed = source.replace(
            "app.api.v1.services.current()",
            &format!("{changed}.current()"),
        );
        let found = mounted_unused(&providers, &changed);
        assert_eq!(found.len(), 1, "{changed}: {found:?}");
        assert!(found[0].ends_with("function 'second'"));
    }
}

#[test]
fn simple_factories_forward_exactly_the_contexts_of_the_mounted_constructor() {
    let providers = [
        ("core.math.nn", include_str!("../../../core/math/nn.vr")),
        (
            "core.math.gpu",
            "public context protocol ComputeDevice { fn device() -> Int; }",
        ),
        (
            "core.context.random",
            "public context Random { fn sample() -> Int; }",
        ),
    ];
    let source = include_str!("../../../core/math/simple.vr");
    let original = mounted_unused(&providers, source);
    let mut mutation = source.to_owned();
    for owner in ["Linear", "LayerNorm", "RMSNorm"] {
        mutation = mutation.replace(&format!("{owner}.new("), "Other.new(");
    }
    let changed = mounted_unused(&providers, &mutation);
    for (name, expected) in [
        ("linear", 2),
        ("linear_no_bias", 2),
        ("layer_norm", 1),
        ("rms_norm", 1),
    ] {
        let suffix = format!("function '{name}'");
        let count =
            |messages: &List<Text>| messages.iter().filter(|msg| msg.ends_with(&suffix)).count();
        assert_eq!(count(&original), 0, "{name}: {original:?}");
        assert_eq!(count(&changed), expected, "{name}: {changed:?}");
    }
}

#[test]
fn mounted_method_needs_unambiguous_public_owner_and_same_context_declaration() {
    let provider = "
        public context Clock { fn now() -> Int; }
        public type Device is { id: Int };
        implement Device { public fn current() -> Int using [Clock] { Clock.now() } }";
    let call = "mount app.services.{Clock as Timer, Device as Board};
        fn stamp() -> Int using [Timer] { Board.current() }";
    let found = |api: &str, caller: &str| {
        mounted_unused(&[("app.services", api), ("app.other", provider)], caller)
    };
    assert!(found(provider, call).is_empty());
    for decorated in [
        provider.replace("public type", "type"),
        provider.replace("public fn", "fn"),
        provider.replace("current()", "current(&self)"),
        provider.replace("using [Clock]", "using [app.other.Clock]"),
        provider.replace("using [Clock]", "using [!Clock]"),
        format!("{provider} implement Device {{ public fn current(n: Int) -> Int {{ n }} }}"),
    ] {
        assert_eq!(found(&decorated, call).len(), 1, "{decorated}");
    }
    for unsupported in [
        call.replace("Board.current()", "Device.current()"),
        call.replace("Board.current()", "Board.current(1)"),
        call.replace("stamp()", "stamp(Board: Int)"),
        call.replace("Clock as Timer", "Clock")
            .replace("using [Timer]", "using [app.other.Clock]"),
        call.replace("Clock as Timer, ", "")
            .replace("fn stamp", "mount app.other.Clock as Timer; fn stamp"),
        format!("mount app.other.Device as Board; {call}"),
        format!("{call} type Board is {{ id: Int }};"),
    ] {
        assert_eq!(found(provider, &unsupported).len(), 1, "{unsupported}");
    }
}

#[test]
fn named_function_import_never_rebinds_a_qualified_requirement_by_leaf() {
    let provider = "public context Clock { fn now() -> Int; }
        public fn fetch() -> Int using [Clock] { Clock.now() }";
    let caller = "mount app.services.{Clock, fetch}; fn stamp() -> Int using [Clock] { fetch() }";
    let check = |api: &str, source: &str| {
        mounted_unused(&[("app.services", api), ("app.other", provider)], source)
    };
    assert!(check(provider, caller).is_empty());
    assert_eq!(
        check(&provider.replace("[Clock]", "[app.other.Clock]"), caller).len(),
        1
    );
    assert_eq!(
        check(provider, &caller.replace("[Clock]", "[app.other.Clock]")).len(),
        1
    );
}

type FrozenMetadata = verum_common::Maybe<std::sync::Arc<verum_types::core_metadata::CoreMetadata>>;

fn frozen_metadata() -> anyhow::Result<FrozenMetadata> {
    use std::{fs, path::PathBuf, sync::Arc};

    // Check mode registers stdlib declarations from the metadata sidecar.
    // With automatic precompilation disabled the binary may embed no prelude.
    if let Some(archive) = std::env::var_os("VERUM_TEST_FROZEN_STDLIB") {
        let archive = PathBuf::from(archive);
        anyhow::ensure!(archive.is_file(), "missing archive {}", archive.display());
        let bytes = fs::read(archive.with_extension("core_metadata"))?;
        let metadata = verum_compiler::embedded_stdlib_metadata::decode_metadata(&bytes)
            .map_err(|err| anyhow::anyhow!("{err}"))?;
        Ok(Some(Arc::new(metadata)))
    } else {
        Ok(None)
    }
}

fn check_forwarding(header: &str, frozen: &FrozenMetadata) -> anyhow::Result<()> {
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session, VerifyMode};

    let project = tempfile::tempdir()?;
    let input = project.path().join("selected_methods.vr");
    let body = r#"
        context Gate { fn ping(); }
        context Other { fn ping(); }
        type Ticket<T> is { value: T };
        implement<T> Ticket<T> {
            fn fetch(&self) -> Int using [Gate] { Gate.ping(); 1 }
        }
        type Local is { value: Int };
        implement Local { fn fetch(&self) -> Int { self.value } }
        fn forward<T>(r: &Ticket<T>) -> Int using [Gate, Other] { r.fetch() }
        fn no_forward(r: &Local) -> Int using [Gate] { r.fetch() }
        "#;
    std::fs::write(&input, format!("{header}\n{body}"))?;
    let mut session = Session::new(CompilerOptions {
        input,
        verify_mode: VerifyMode::Runtime,
        check_only: true,
        ..Default::default()
    });
    {
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        if let Some(metadata) = frozen {
            pipeline.set_stdlib_metadata(std::sync::Arc::clone(metadata));
        }
        pipeline.run_check_only()?;
    }
    let output = session.format_diagnostics();
    assert_eq!(
        output.matches("never used in function").count(),
        2,
        "{output}"
    );
    for (context, caller) in [("Other", "forward"), ("Gate", "no_forward")] {
        let expected = format!(
            "Context '{context}' declared in 'using' clause but never used in function '{caller}'"
        );
        assert!(output.contains(&expected), "{output}");
    }
    Ok(())
}

#[test]
fn checked_borrowed_receiver_consumes_only_the_selected_requirement() -> anyhow::Result<()> {
    let frozen = frozen_metadata()?;
    check_forwarding("module selected_methods;", &frozen)?;
    check_forwarding("", &frozen)
}

#[test]
fn project_check_resolves_mounts_after_registration_and_keeps_partial_diagnostics()
-> anyhow::Result<()> {
    use std::{fs, sync::Arc};
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

    let frozen = frozen_metadata()?;
    for partial in [false, true] {
        let project = tempfile::tempdir()?;
        let src = project.path().join("src");
        fs::create_dir(&src)?;
        fs::write(
            project.path().join("verum.toml"),
            "[cog]\nname = \"ctxw\"\nversion = \"0.1.0\"\n",
        )?;
        fs::write(
            src.join("amb.vr"),
            "module ctxw.amb; public context Clock { fn now_ms() -> Int; }",
        )?;
        fs::write(
            src.join("main.vr"),
            "mount ctxw.amb.{Clock};
             fn stamp() -> Int using [Clock] { Clock.now_ms() }
             public fn main() -> Int { 0 }",
        )?;
        // Headerless siblings still have a path for resolving super.
        fs::write(
            src.join("client.vr"),
            "mount super.amb.{Clock}; fn ping() -> Int using [Clock] { 0 }",
        )?;
        if partial {
            fs::write(src.join("broken.vr"), "fn missing(")?;
        }

        let log = project.path().join("context.log");
        let trace = tracing_subscriber::fmt()
            .with_max_level(tracing::Level::WARN)
            .without_time()
            .with_ansi(false)
            .with_writer(std::sync::Mutex::new(fs::File::create(&log)?))
            .finish();
        let mut session = Session::new(CompilerOptions {
            input: src,
            ..Default::default()
        });
        let report = tracing::subscriber::with_default(trace, || {
            let mut pipeline = CompilationPipeline::new_check(&mut session);
            if let Some(metadata) = &frozen {
                pipeline.set_stdlib_metadata(Arc::clone(metadata));
            }
            pipeline.check_project()
        })?;
        let trace_output = fs::read_to_string(log)?;
        let output = session.format_diagnostics();
        assert_eq!(report.user_errors > 0, partial, "{output}");
        assert_eq!(report.warnings, session.warning_count(), "{output}");
        assert_eq!(report.warnings, 1, "{output}");
        assert!(
            !trace_output.contains("never used in function 'ping'")
                && !trace_output.contains("has no matching context declaration"),
            "{trace_output}"
        );
        assert!(
            !output.contains("has no matching context declaration"),
            "{output}"
        );
        assert_eq!(
            output.matches("never used in function 'ping'").count(),
            1,
            "{output}"
        );
        let diagnostics = session.diagnostics();
        let warning = diagnostics
            .iter()
            .find(|diagnostic| diagnostic.is_warning())
            .unwrap();
        let span = warning
            .primary_span()
            .expect("source location of unused context");
        assert!(
            span.file.ends_with("client.vr") && span.line == 1,
            "{output}"
        );
        assert!(!warning.message().contains("Context: Context"), "{output}");
    }
    Ok(())
}

#[test]
fn instance_receivers_require_a_unique_binding_and_return_type() {
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type Device is { id: Int };
        implement Device {
            fn create() -> Self { Device { id: 0 } }
            fn number() -> Int { 0 }
            fn read(&self) -> Int using [ComputeDevice] { ComputeDevice.device() }
        }";
    for body in [
        "let d: Device = Device.create(); d.read()",
        "let d = Device.create(); d.read()",
    ] {
        let found = unused(&format!(
            "{source} fn run() -> Int using [ComputeDevice] {{ {body} }}"
        ));
        assert!(found.is_empty(), "{body}: {found:?}");
    }
    for body in [
        "let d = Device.number(); d.read()",
        "let d = Device.create(); let d = 1; d.read()",
        "let d = Device.create(); d.read(1)",
        "if true { let d = Device.create(); } d.read()",
    ] {
        let found = unused(&format!(
            "{source} fn run() -> Int using [ComputeDevice] {{ {body} }}"
        ));
        assert_eq!(found.len(), 1, "{body}: {found:?}");
    }
}

#[test]
fn explicit_generic_constructor_excludes_restricted_implementations() {
    let src = "
        context ComputeDevice { fn device() -> Int; }
        type Layer<T> is { input: T };
        implement<T> Layer<T> {
            fn create() -> Int using [ComputeDevice] { ComputeDevice.device() }
        }
        fn run<T>() -> Int using [ComputeDevice] { Layer<T>.create() }";
    assert!(unused(src).is_empty());
    for changed in [
        src.replace("implement<T> Layer<T>", "implement Layer<Int>"),
        src.replace("Layer<T>.create()", "Layer<T, T>.create()"),
        src.replace("Layer<T>.create()", "Layer.create()"),
    ] {
        assert_eq!(unused(&changed).len(), 1, "{changed}");
    }
}

#[test]
fn single_protocol_bound_resolves_mounted_context_through_aliases() {
    let api = "
        public context AstAccess { fn count() -> Int; }
        public type ToTokens is protocol {
            meta fn to_tokens(&self) -> Int using AstAccess;
        };";
    let src = "
        mount app.meta.{ToTokens as Emit, AstAccess as Access};
        fn interpolate<T: Emit>(value: T) -> Int using Access { value.to_tokens() }";
    let providers = [("app.meta", api)];
    let found = mounted_unused(&providers, src);
    assert!(found.is_empty(), "{found:?}");
    for changed in [
        src.replace("T: Emit", "T"),
        src.replace("value: T", "value: Int"),
        src.replace("value.to_tokens()", "other.to_tokens()"),
        src.replace("value.to_tokens()", "value.to_tokens(1)"),
    ] {
        let found = mounted_unused(&providers, &changed);
        assert_eq!(found.len(), 1, "{changed}: {found:?}");
    }
}

#[test]
fn neural_layer_fields_and_parameter_initializers_forward_real_contexts() {
    let providers = [
        (
            "core.math.gpu",
            "public context protocol ComputeDevice { fn device() -> Int; }",
        ),
        (
            "core.context.random",
            "public context Random { fn sample() -> Int; }",
        ),
        (
            "core.math.tensor",
            include_str!("../../../core/math/tensor.vr"),
        ),
    ];
    let source = include_str!("../../../core/math/nn.vr");
    let baseline = mounted_unused(&providers, source);
    let mutation = source
        .replace(
            "weight.kaiming_uniform(fan_in)",
            "unbound_receiver.kaiming_uniform(fan_in)",
        )
        .replace("self.dropout.forward(", "unbound_receiver.dropout.forward(");
    let changed = mounted_unused(&providers, &mutation);
    for (name, additional) in [("new", 2), ("forward", 4)] {
        let suffix = format!("function '{name}'");
        let count =
            |messages: &List<Text>| messages.iter().filter(|msg| msg.ends_with(&suffix)).count();
        assert_eq!(
            count(&changed),
            count(&baseline) + additional,
            "{name}: {baseline:?} / {changed:?}"
        );
    }
}

#[test]
fn matched_attention_layer_forwards_both_requirements_of_its_protocol() {
    let providers = [
        ("core.math.nn", include_str!("../../../core/math/nn.vr")),
        (
            "core.math.gpu",
            "public context protocol ComputeDevice { fn device() -> Int; }",
        ),
        (
            "core.context.random",
            "public context Random { fn sample() -> Int; }",
        ),
    ];
    let source = include_str!("../../../core/math/ssm.vr");
    let original = mounted_unused(&providers, source);
    let changed = mounted_unused(
        &providers,
        &source.replace(
            "let h_attn = attention.forward(",
            "let h_attn = unrelated.forward(",
        ),
    );
    for context in ["Random", "ComputeDevice"] {
        let count = |messages: &List<Text>| {
            messages
                .iter()
                .filter(|m| {
                    m.contains(&format!("'{context}'")) && m.ends_with("function 'forward'")
                })
                .count()
        };
        assert_eq!(
            count(&changed),
            count(&original) + 1,
            "{context}: {original:?} / {changed:?}"
        );
    }
}

#[test]
fn variant_receiver_requires_its_own_arm_and_mounted_protocol_contract() {
    let provider = "
        public context Clock { fn now() -> Int; }
        public type Tick is protocol { fn read(&self) -> Int using [Clock]; };
        public type Timer is { id: Int };
        implement Tick for Timer {
            fn read(&self) -> Int using [Clock] { Clock.now() }
        }";
    let source = "
        mount app.clock.{Clock, Tick, Timer};
        type Mode is Active { timer: Timer } | Idle;
        implement Mode {
            fn run(&self) -> Int using [Clock] {
                match self { Mode.Active { timer } => timer.read(), Mode.Idle => 0 }
            }
        }";
    let found = |api: &str, src: &str| mounted_unused(&[("app.clock", api)], src);
    let warnings = found(provider, source);
    assert!(warnings.is_empty(), "{warnings:?}");
    for changed in [
        source.replace("match self", "match other"),
        source.replace("Mode.Active", "Other.Active"),
        source.replace("timer: Timer", "timer: Int"),
        source.replace("Clock, Tick, Timer", "Clock, Timer"),
        source.replace("timer.read()", "{ let timer = 0; timer.read() }"),
        source.replace(
            "timer.read(), Mode.Idle => 0",
            "0, Mode.Idle => timer.read()",
        ),
    ] {
        let warnings = found(provider, &changed);
        assert_eq!(warnings.len(), 1, "{changed}: {warnings:?}");
    }
    for changed in [
        provider.replace("using [Clock];", ";"),
        provider.replace("public type Tick", "type Tick"),
        provider.replace(
            "read(&self) -> Int using [Clock];",
            "read(&self, x: Int) -> Int using [Clock];",
        ),
        format!("{provider} implement Timer {{ public fn read(&self) -> Int {{ 0 }} }}"),
    ] {
        let warnings = found(&changed, source);
        assert_eq!(warnings.len(), 1, "{changed}: {warnings:?}");
    }
}

#[test]
fn distributed_layer_initializer_uses_mounted_instance_method() {
    let providers = [
        (
            "core.math.gpu",
            "public context protocol ComputeDevice { fn device() -> Int; }",
        ),
        (
            "core.context.random",
            "public context Random { fn sample() -> Int; }",
        ),
        ("core.math.nn", include_str!("../../../core/math/nn.vr")),
    ];
    let source = include_str!("../../../core/math/distributed.vr");
    let baseline = mounted_unused(&providers, source);
    let mutation = source.replace(
        "weight.kaiming_uniform(",
        "unbound_receiver.kaiming_uniform(",
    );
    let changed = mounted_unused(&providers, &mutation);
    let count = |messages: &List<Text>| {
        messages
            .iter()
            .filter(|msg| msg.contains("'Random'") && msg.ends_with("function 'new'"))
            .count()
    };
    assert_eq!(count(&baseline), 0, "{baseline:?}");
    assert_eq!(count(&changed), 2, "{changed:?}");
}

#[test]
fn field_calls_respect_declaration_binders_and_implementation_constraints() {
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type Worker<T> is { item: T };
        implement<T> Worker<T> {
            fn read(&self) -> Int using [ComputeDevice] { ComputeDevice.device() }
        }
        type Parent<T> is { child: Worker<T> };
        implement<T> Parent<T> {
            fn run(&self) -> Int using [ComputeDevice] { self.child.read() }
        }";
    let found = unused(source);
    assert!(found.is_empty(), "{found:?}");
    for restricted in [
        source.replace("implement<T> Worker<T>", "implement Worker<Int>"),
        source.replace("implement<T> Worker<T>", "implement<T: Ord> Worker<T>"),
        source.replace("child: Worker<T>", "child: Worker<T, T>"),
        source.replace("self.child.read()", "other.child.read()"),
        source
            .replace(
                "type Worker<T> is { item: T };",
                "type Worker is { item: Int };",
            )
            .replace("implement<T> Worker<T>", "implement Worker")
            .replace(
                "type Parent<T> is { child: Worker<T> };",
                "type Parent<Worker> is { child: Worker };",
            ),
    ] {
        let warnings = unused(&restricted);
        assert_eq!(warnings.len(), 1, "{restricted}: {warnings:?}");
        assert!(warnings[0].ends_with("function 'run'"));
    }
}

#[test]
fn meta_parameters_match_structurally_and_resource_exhaustion_is_not_equality() {
    use verum_ast::source_definition::{Limits, equal_generic_parameters};
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type Worker<D: meta USize{D > 0}> is { id: Int };
        implement<D: meta USize{D > 0}> Worker<D> {
            fn create() -> Int using [ComputeDevice] { ComputeDevice.device() }
        }
        fn run<D: meta USize{D > 0}>() -> Int using [ComputeDevice] { Worker<D>.create() }";
    let module = Parser::new(source).parse_module().unwrap();
    let decl = module
        .items
        .iter()
        .find_map(|item| item.kind.as_type_decl())
        .unwrap();
    let block = module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            verum_ast::ItemKind::Impl(block) => Some(block),
            _ => None,
        })
        .unwrap();
    let equal = |limits| {
        equal_generic_parameters(decl.generics.as_slice(), block.generics.as_slice(), limits)
    };
    assert_eq!(equal(Limits::default()), Ok(true));
    assert!(
        equal(Limits {
            nodes: 0,
            ..Limits::default()
        })
        .is_err()
    );
    assert!(
        equal(Limits {
            bytes: 1,
            ..Limits::default()
        })
        .is_err()
    );
    let found = unused(source);
    assert!(found.is_empty(), "{found:?}");
    let stronger = source.replace(
        "implement<D: meta USize{D > 0}>",
        "implement<D: meta USize{D > 1}>",
    );
    let warnings = unused(&stronger);
    assert_eq!(warnings.len(), 1, "{warnings:?}");
}

#[test]
fn required_protocol_contexts_belong_to_the_exact_method_contract() {
    let source = "
        context ComputeDevice { fn device() -> Int; }
        type ToWord is protocol { fn word(&self) -> Int using [ComputeDevice]; };
        type Entry is { value: Int };
        implement ToWord for Entry {
            fn word(&self) -> Int using [ComputeDevice] { self.value }
        }";
    assert!(unused(source).is_empty());
    for other in [
        source.replace("implement ToWord for", "implement"),
        source.replace("implement ToWord", "implement other.ToWord"),
        source.replace("using [ComputeDevice];", ";"),
        source.replace("Int using [ComputeDevice];", "Bool using [ComputeDevice];"),
        source.replace("word(&self) -> Int using [ComputeDevice];", "word(self) -> Int using [ComputeDevice];"),
        source.replace("ToWord for", "Other for"),
        source.replace("[ComputeDevice] {", "[ComputeDevice] where type Entry: Clone {"),
        source.replace("using [ComputeDevice] {", "using [ComputeDevice, Other] {"),
    ] {
        assert_eq!(unused(&other).len(), 1, "{other}");
    }
}

#[test]
fn meta_protocol_contexts_survive_type_checking() {
    use verum_ast::{
        ItemKind, TypeDeclBody,
        decl::{ImplItemKind, ProtocolItemKind},
        source_signature::{PureWriteEvidence, pure_write_evidence},
    };

    let source = "
        context AstAccess { fn get() -> Int; }
        type ToTokens is protocol {
            meta fn to_tokens(&self) -> TokenStream using AstAccess;
        };
        type TokenStream is { value: Int };
        implement ToTokens for TokenStream {
            meta fn to_tokens(&self) -> TokenStream using AstAccess { *self }
        }
        meta fn next(item: TokenStream) -> TokenStream using AstAccess {
            item.to_tokens()
        }";
    let mut module = Parser::new(source).parse_module().unwrap();
    let warnings = |module: &verum_ast::Module| {
        ContextValidationPhase::new()
            .validate_module_public(module)
            .unwrap()
            .iter()
            .filter(|d| {
                d.message().contains("Context 'AstAccess' declared")
                    && d.message().contains("never used")
            })
            .count()
    };
    assert_eq!(warnings(&module), 0);
    let mut checker = verum_types::TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("app.tokens");
    checker.register_stdlib_types_for_module(&module);
    let errors = checker.with_prepared_module(&module, |checker| {
        let errors = checker.check_prepared_module_bodies(&module);
        assert!(errors.is_empty(), "{errors:?}");
    });
    assert!(errors.is_empty(), "{errors:?}");
    checker.take_commit_state().commit(&mut module);

    let ItemKind::Impl(block) = &module.items[3].kind else {
        panic!()
    };
    let ImplItemKind::Function(method) = &block.items[0].kind else {
        panic!()
    };
    assert_eq!(pure_write_evidence(method), Some(PureWriteEvidence::Body));
    assert_eq!(warnings(&module), 0);
    let ItemKind::Type(decl) = &mut module.items[1].kind else {
        panic!()
    };
    let TypeDeclBody::Protocol(protocol) = &mut decl.body else {
        panic!()
    };
    let ProtocolItemKind::Function { decl, .. } = &mut protocol.items[0].kind else {
        panic!()
    };
    assert_eq!(pure_write_evidence(decl), Some(PureWriteEvidence::Protocol));
    decl.contexts.clear();
    // Neither the implementation nor its caller can claim a context
    // obligation through a protocol that does not require it.
    assert_eq!(warnings(&module), 2);
}

#[test]
fn to_tokens_implementations_share_the_ast_access_obligation() {
    let source = include_str!("../../../core/meta/contexts.vr");
    let section = &source[source.find("public type ToTokens is protocol").unwrap()..];
    let warnings = |text: &str| {
        let module = Parser::new(text).parse_module().unwrap();
        ContextValidationPhase::with_undefined_allowed()
            .validate_module_public(&module).unwrap().iter()
            .filter(|d| d.message().contains("Context 'AstAccess' declared")
                && d.message().contains("never used"))
            .count()
    };
    assert_eq!(warnings(section), 0);
    assert_eq!(warnings(&section.replacen("using AstAccess;", ";", 1)), 5);
}

#[test]
fn borrowed_list_field_dispatch_requires_the_real_list_export_and_loop_binding() {
    let registry = source_registry(&[
        (
            "core.collections.list",
            "public type List<T> is { item: T };",
        ),
        ("core.prelude", "public mount super.collections.list.List;"),
        ("app.counterfeit", "public type List<T> is { item: T };"),
    ]);
    let source = "
        mount core.prelude.List as Layers;
        context ComputeDevice { fn device() -> Int; }
        type Layer<T> is { item: T };
        implement<T> Layer<T> {
            fn forward(&self) -> Int using [ComputeDevice] { ComputeDevice.device() }
        }
        type Network<T> is { layers: Layers<Layer<T>> };
        implement<T> Network<T> {
            fn run(&self) -> Int using [ComputeDevice] {
                for lyr in &self.layers { lyr.forward(); }
                0
            }
        }";
    let warnings = |src: &str| {
        let module = Parser::new(src).parse_module().unwrap();
        ContextValidationPhase::new()
            .with_mounts(&module, "app.net", &registry, |_, _| false)
            .validate_module_public(&module)
            .unwrap()
            .iter()
            .filter(|d| d.message().contains("never used"))
            .count()
    };
    assert_eq!(warnings(source), 0);
    for changed in [
        source.replace("core.prelude", "app.counterfeit"),
        source.replace("&self.layers", "&other.layers"),
        source.replace("lyr.forward();", "let lyr = 1; lyr.forward();"),
        source.replace("{ lyr.forward(); }", "{} lyr.forward();"),
        source.replace("implement<T> Layer<T>", "implement Layer<Int>"),
        source.replace("Layers<Layer<T>>", "Layers<Int>"),
    ] {
        assert_eq!(warnings(&changed), 1, "{changed}");
    }
}
