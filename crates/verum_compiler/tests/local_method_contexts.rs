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

fn mounted_unused(providers: &[(&str, &str)], source: &str) -> List<Text> {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry};
    let mut registry = ModuleRegistry::new();
    for &(path, code) in providers {
        let module = Parser::new(code).parse_module().unwrap();
        let file = module.file_id;
        registry.register(ModuleInfo::new(
            registry.allocate_id(),
            ModulePath::from_str(path),
            module,
            file,
            code.into(),
        ));
    }
    let module = Parser::new(source).parse_module().unwrap();
    ContextValidationPhase::new()
        .with_mounts(&module, "core.math.simple", &registry, |_, _| false)
        .validate_module_public(&module)
        .expect("valid context declarations")
        .iter()
        .map(|d| d.message().to_string())
        .filter(|message| message.contains("never used"))
        .map(Text::from)
        .collect()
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

#[test]
fn project_check_resolves_mounts_after_registration_and_keeps_partial_diagnostics()
-> anyhow::Result<()> {
    use std::fs;
    use verum_compiler::{CompilationPipeline, CompilerOptions, Session};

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
            CompilationPipeline::new_check(&mut session).check_project()
        })?;
        let output = fs::read_to_string(log)?;
        assert_eq!(
            report.user_errors > 0,
            partial,
            "{}",
            session.format_diagnostics()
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
        let warning = output
            .lines()
            .find(|line| line.contains("never used in function 'ping'"))
            .unwrap();
        assert!(warning.contains("client.vr:1:") || warning.contains("client: Context"), "{warning}");
        assert!(!warning.contains("Context: Context"), "{warning}");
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
            "unknown.kaiming_uniform(fan_in)",
        )
        .replace("self.dropout.forward(", "unknown.dropout.forward(");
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
    let mutation = source.replace("weight.kaiming_uniform(", "unknown.kaiming_uniform(");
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
