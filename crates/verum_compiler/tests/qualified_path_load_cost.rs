//! T0870 — reaching a name through its full path must not cost more
//! than reaching it through a `mount`.
//!
//! Both spellings name the same function and produce the same program:
//!
//! ```verum
//! mount core.time.Duration;   fn main() { Duration.from_secs(30); }
//! fn main() { core.time.Duration.from_secs(30); }
//! ```
//!
//! Measured before the fix, on that one-line program: the mounted
//! spelling loaded **11** archive modules (9,886 functions) and ran in
//! under a second; the qualified spelling loaded **582** modules
//! (48,815 functions) and took **6 minutes 19 seconds**. The docs teach
//! the qualified form as the way to use a name once without importing
//! it, so a documented idiom read as a hang.
//!
//! The cost is asserted as a MODULE COUNT rather than a wall-clock
//! time. A timing assertion on a shared machine measures the
//! neighbours; the module count is the thing that actually differs, and
//! it is stable.

use verum_fast_parser::Parser;

/// Load the embedded archive against a source module and report how many
/// archive modules the lazy loader pulled in.
fn modules_loaded(code: &str) -> usize {
    let mut parser = Parser::new(code);
    let module = parser.parse_module().expect("parse should succeed");

    let mut codegen = verum_vbc::codegen::VbcCodegen::new();
    codegen.register_builtin_variants();

    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
        .expect("the embedded runtime archive must be available for this gate");

    let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(&archive);
    let (fn_modules, _type_modules) = cache.apply_lazy_with_types(&mut codegen,
        &module,
        // No sibling modules: this gate measures the cost of loading ONE
        // module's qualified paths, and an empty slice is what the call
        // did before 658e30c9c gave the method a fourth parameter.
        &[],
    ).expect("valid archive");
    fn_modules
}

const MOUNTED: &str = r#"
mount core.time.Duration;

fn main() {
    let d = Duration.from_secs(30);
    print("x");
}
"#;

const QUALIFIED: &str = r#"
fn main() {
    let d = core.time.Duration.from_secs(30);
    print("x");
}
"#;

/// The control. If the mounted spelling ever stops being frugal, the
/// ratio below would pass for the wrong reason.
#[test]
fn the_mounted_spelling_loads_a_handful_of_modules() {
    let mounted = modules_loaded(MOUNTED);
    assert!(
        mounted > 0,
        "the mounted spelling must load SOMETHING — a zero here means \
         the harness never reached the archive"
    );
    assert!(
        mounted <= 60,
        "the mounted spelling loaded {mounted} modules; it used to load 11, \
         and this gate compares against it"
    );
}

#[test]
fn a_qualified_path_costs_the_same_order_as_a_mount() {
    let mounted = modules_loaded(MOUNTED);
    let qualified = modules_loaded(QUALIFIED);

    // Deliberately generous: the point is to catch a cliff, not to pin
    // an exact number that legitimate stdlib growth would break.
    assert!(
        qualified <= mounted * 3,
        "reaching a name through its full path loaded {qualified} archive \
         modules where the mounted spelling loaded {mounted}. Both name the \
         same function. The gap was 582 vs 11 when this was first measured, \
         and it read as a hang."
    );
}

fn mounted_print_archive() -> verum_vbc::module::VbcModule {
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
    let archive =
        verum_compiler::embedded_stdlib_vbc::get_runtime_archive().expect("fresh embedded runtime");
    // An ambient print emits DebugPrint. These checks need the actual stdio
    // closure, without directly mounting the iterator or cleanup providers.
    let source = Parser::new(
        r#"
        mount core.io.stdio.{print};
        fn main() { let message = "smoke"; print(&message); }
        "#,
    )
    .parse_module()
    .unwrap();
    let mut config = CodegenConfig::new("main");
    config.strict_codegen = true;
    let mut codegen = VbcCodegen::with_config(config);
    codegen.initialize();
    codegen.register_builtin_variants();
    codegen.register_stdlib_constants();
    codegen.register_stdlib_intrinsics();
    codegen.register_runtime_io_functions();
    let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(archive);
    let (loaded, _) = cache
        .apply_lazy_with_types(&mut codegen, &source, &[])
        .unwrap();
    assert!(
        loaded > 0 && loaded <= 60 && loaded < archive.module_count(),
        "unexpected closure of {loaded} groups"
    );
    codegen.collect_protocol_definitions(&source);
    codegen.collect_unit_declarations(&[&source]).unwrap();
    codegen.mark_user_defined_types(&source);
    codegen.resolve_pending_imports();
    codegen.compile_pending_default_methods().unwrap();
    codegen.compile_module_items(&source).unwrap();
    let mut module = codegen.finalize_module().expect("strict assembly");
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    let main = module
        .get_function(module.find_function_by_name("main").unwrap())
        .unwrap();
    let print = module.find_function_by_name("core.io.stdio.print").unwrap();
    let start = main.bytecode_offset as usize;
    let body = &module.bytecode[start..start + main.bytecode_length as usize];
    let code = verum_vbc::bytecode::decode_instructions(body).unwrap();
    assert!(
        code.iter().any(|op| matches!(op,
            verum_vbc::Instruction::Call { func_id, .. }
            | verum_vbc::Instruction::TailCall { func_id, .. }
            if module.resolved_function_id(*func_id) == print
        )),
        "the explicit mount must call the stdio declaration"
    );
    module
}

#[test]
fn print_retains_the_static_implementation_for_chars_collect() {
    use verum_vbc::{Instruction, TypeId, TypeRef, mono::TypeSubstitution};

    let mut module = mounted_print_archive();
    let list = module.types.iter().find(|ty| {
        module.get_string(ty.name) == Some("List")
            && ty.origin_module.and_then(|id| module.get_string(id)) == Some("core.collections.list")
    }).expect("the imported nominal List").id;
    let expected = TypeRef::instantiated(list, [TypeRef::Concrete(TypeId::CHAR)]);
    let collect = module.get_function(
        module.find_function_by_name("core.text.text.Chars.collect").unwrap(),
    ).unwrap();
    let start = collect.bytecode_offset as usize;
    let body = verum_vbc::bytecode::decode_instructions(
        &module.bytecode[start..start + collect.bytecode_length as usize],
    ).unwrap();
    let selector = module.strings.lookup("static:core.base.iterator.FromIterator.from_iter").unwrap();
    let (receiver, application, method_args, argc) = body.windows(3).find_map(|call| match call {
        [Instruction::SetCallWitness { type_args },
         Instruction::BindProtocolReceiver { receiver, application },
         Instruction::CallM { method_id, args, .. }] if *method_id == selector.0 =>
            Some((receiver, application, type_args, args.count)),
        _ => None,
    }).expect("actual static call in the archived generic default");
    assert!(matches!(receiver, TypeRef::Generic(_)));
    let bindings = TypeSubstitution::from_function(collect, std::slice::from_ref(&expected)).unwrap();
    let receiver = bindings.apply(receiver).unwrap();
    assert_eq!(receiver, expected);
    let application = bindings.apply(application).unwrap();
    let args: verum_common::List<_> = method_args.iter().map(|ty| bindings.apply(ty).unwrap()).collect();
    assert_eq!(args.as_slice(), std::slice::from_ref(collect.source_receiver.as_ref().unwrap()));
    let (selected, arguments) = module.try_applied_bound_method(
        &receiver, selector, argc, Some(&application), &args,
    ).unwrap().expect("retained implementation");
    let target = module.get_function(selected).unwrap();
    assert!(target.has_source_body && target.has_definition());
    assert_eq!(target.parent_type, Some(list));
    let substitution = TypeSubstitution::from_function(target, &arguments).unwrap();
    assert_eq!(substitution.apply(target.source_receiver.as_ref().unwrap()).unwrap(), receiver);

    let wrong = TypeRef::instantiated(application.base_type_id().unwrap(), [TypeRef::Concrete(TypeId::INT)]);
    assert!(module.try_applied_bound_method(&receiver, selector, argc, Some(&wrong), &args).is_err());
    // Text has the same static member and item type. Its body cannot
    // discharge the List implementation's declaration or receiver.
    let (other, _) = module.try_applied_bound_method(
        &TypeRef::Concrete(TypeId::TEXT), selector, argc, Some(&application), &args,
    ).unwrap().unwrap();
    assert_ne!(other, selected);
    let mut replaced = 0;
    for owner in module.types.iter_mut().filter(|ty| ty.id == list) {
        for id in owner.protocols.iter_mut().flat_map(|row| &mut row.methods) {
            if *id == selected.0 {
                *id = other.0;
                replaced += 1;
            }
        }
    }
    assert!(replaced > 0);
    assert!(module.try_applied_bound_method(&receiver, selector, argc, Some(&application), &args).is_err());
}

/// The dependency copy in a retained body can identify a protocol
/// implementation, but only the declaring archive owns the function.
#[test]
fn print_retains_checked_iterator_slots_without_publishing_a_sibling() {
    use verum_vbc::{FunctionId, TypeRef, types::TypeId};
    let mut module = mounted_print_archive();
    let next = module
        .strings
        .lookup("dyn:core.base.iterator.Iterator.next")
        .unwrap();
    let receiver = |arg| TypeRef::instantiated(TypeId::RANGE, [TypeRef::Concrete(arg)]);
    let method = |arg| {
        let expected = receiver(arg);
        let (id, args) = module
            .try_bound_method(&expected, next, 0)
            .unwrap()
            .unwrap();
        let body = module.get_function(id).unwrap();
        assert_eq!(body.source_receiver.as_ref(), Some(&expected));
        assert!(args.is_empty() && body.has_source_body && body.has_definition());
        id
    };
    let signed = method(TypeId::INT);
    let unsigned = method(TypeId::U64);
    assert_ne!(signed, unsigned);
    assert!(
        module
            .try_bound_method(&receiver(TypeId::BOOL), next, 0)
            .is_err()
    );
    use verum_vbc::{
        Instruction,
        mono::{InstantiationGraph, discover_call_instantiations},
    };
    let mut calls = verum_common::List::new();
    for function in &module.functions {
        if !module
            .get_string(function.name)
            .is_some_and(|name| name.starts_with("core.io."))
        {
            continue;
        }
        let start = function.bytecode_offset as usize;
        let bytes = &module.bytecode[start..start + function.bytecode_length as usize];
        let body = verum_vbc::bytecode::decode_instructions(bytes).unwrap();
        for pair in body.windows(2) {
            if let [
                Instruction::BindMethodReceiver { type_ref },
                Instruction::CallM { method_id, .. },
            ] = pair
                && *method_id == next.0
                && *type_ref == receiver(TypeId::INT)
            {
                discover_call_instantiations(
                    &module,
                    pair,
                    function.func_id_base,
                    &mut InstantiationGraph::new(),
                )
                .expect("an actual retained call needs its dependency's body");
                calls.push(([pair[0].clone(), pair[1].clone()], function.func_id_base));
            }
        }
    }
    assert!(
        !calls.is_empty(),
        "expected an actual Range<Int> call from an imported body"
    );

    // A real retained call must need that exact slot. Substituting another
    // implementation of the same protocol member cannot satisfy it.
    let mut replaced = 0;
    for owner in module.types.iter_mut().filter(|ty| ty.id == TypeId::RANGE) {
        for row in &mut owner.protocols {
            for id in &mut row.methods {
                if FunctionId(*id) == signed {
                    *id = unsigned.0;
                    replaced += 1;
                }
            }
        }
    }
    assert!(replaced > 0);
    assert!(
        module
            .try_bound_method(&receiver(TypeId::INT), next, 0)
            .is_err()
    );
    for (pair, base) in calls {
        let failure =
            discover_call_instantiations(&module, &pair, base, &mut InstantiationGraph::new())
                .expect_err("wrong concrete receiver");
        assert!(failure.to_string().contains("Iterator.next"), "{failure}");
    }
}

#[test]
fn duration_methods_have_live_owner_bodies() {
    use verum_vbc::{
        codegen::{CodegenConfig, VbcCodegen},
        interpreter::Interpreter,
    };
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
    let cache = verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(archive);
    for code in [
        "module app; mount core.time.Duration; fn main() -> Int { let d = Duration.from_secs(30); d.as_secs() }",
        "module app; fn main() -> Int { let d = core.time.Duration.from_secs(30); d.as_secs() }",
    ] {
        let user = Parser::new(code).parse_module().unwrap();
        let mut config = CodegenConfig::new("app");
        config.strict_codegen = true;
        let mut codegen = VbcCodegen::with_config(config);
        codegen.initialize();
        codegen.register_builtin_variants();
        codegen.register_stdlib_constants();
        codegen.register_stdlib_intrinsics();
        let (loaded, _) = cache
            .apply_lazy_with_types(&mut codegen, &user, &[])
            .unwrap();
        assert!((1..=60).contains(&loaded), "{code} loaded {loaded} groups");
        codegen.collect_protocol_definitions(&user);
        codegen.collect_unit_declarations(&[&user]).unwrap();
        codegen.mark_user_defined_types(&user);
        codegen.resolve_pending_imports();
        codegen.compile_pending_default_methods().unwrap();
        codegen.compile_module_items(&user).unwrap();
        let mut module = codegen.finalize_module().expect("strict assembly");
        module.synthesize_intrinsic_band_wrappers();
        module.resolve_protocol_dispatch();
        let entry = module.find_function_by_name("app.main").unwrap();
        // This is the compiler's live, lazily linked image. As in the
        // interpreter pipeline, initialize it in-process. Standalone files
        // require closed imports and are tested with try_new_validated.
        let mut vm = Interpreter::try_new(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(30),
            "{code}"
        );
    }
}

#[test]
fn a_local_binding_cannot_shadow_an_archive_method_selector() {
    use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
    use verum_vbc::{
        archive::ArchiveBuilder,
        codegen::{CodegenConfig, VbcCodegen},
        interpreter::Interpreter,
    };
    let provider = Parser::new(
        "module sensor;
         public type Reading is ();
         implement Reading { public fn level(&self) -> Int { 42 } }
         public fn sample() -> Reading { Reading }",
    )
    .parse_module()
    .unwrap();
    let unit = VbcCodegen::with_config(CodegenConfig::new("sensor"))
        .compile_module(&provider)
        .unwrap();
    let mut builder = ArchiveBuilder::new();
    builder.add_module("sensor", &unit, &[]).unwrap();
    let archive = builder.finish();
    let cache = ArchiveCtxCache::new(&archive);
    for body in [
        "let level = sample().level(); level",
        "let level = 1; sample().level() + level - 1",
    ] {
        let source = format!("module app; mount sensor.sample; fn main() -> Int {{ {body} }}");
        let app = Parser::new(&source).parse_module().unwrap();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        cache.apply_lazy_with_types(&mut codegen, &app, &[]).unwrap();
        codegen.collect_unit_declarations(&[&app]).unwrap();
        codegen.resolve_pending_imports();
        codegen.compile_module_items(&app).unwrap();
        let module = codegen.finalize_module().unwrap();
        let entry = module.find_function_by_name("app.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
    }
}

#[test]
fn shared_strings_do_not_publish_declarations() {
    use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
    use verum_vbc::{
        archive::ArchiveBuilder,
        codegen::{CodegenConfig, VbcCodegen},
    };
    let compile = |owner: &str, code: &str| {
        let ast = Parser::new(code).parse_module().unwrap();
        VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&ast)
            .unwrap()
    };
    let clock = compile(
        "clock",
        "public fn tick_once() -> Int { 42 } public type Clock is (); implement Clock { public fn tick_by(n: Int) -> Int { n * 3 } }",
    );
    let mut decoy = compile("decoy", "public fn unrelated() -> Int { 90 }");
    decoy.intern_string("tick_by");
    decoy.intern_string("tick_once");
    let app = Parser::new("mount clock.Clock; fn main() -> Int { Clock.tick_by(10) }")
        .parse_module()
        .unwrap();
    for modules in [[&clock, &decoy], [&decoy, &clock]] {
        let mut builder = ArchiveBuilder::new();
        for module in modules {
            builder.add_module(&module.name, module, &[]).unwrap();
        }
        let archive = builder.finish();
        let cache = ArchiveCtxCache::new(&archive);
        // Metadata-only consumers do not run the body reachability pass.
        // An actual bare request must still reach its declaring module.
        let bare = Parser::new("fn main() -> Int { tick_once() }")
            .parse_module()
            .unwrap();
        let mut metadata = verum_vbc::codegen::CodegenContext::new();
        let mut next = 0;
        cache.apply_lazy(&mut metadata, &bare, &mut next).unwrap();
        assert!(
            metadata
                .lookup_qualified_function("clock.tick_once")
                .is_some()
        );
        // The metadata loader reserves one ID per descriptor in decoded entries.
        assert_eq!(next as usize, clock.functions.len());
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        let (loaded, _) = cache
            .apply_lazy_with_types(&mut codegen, &app, &[])
            .unwrap();
        assert_eq!(loaded, 1, "an incidental string must not select the decoy");
        let ctx = codegen.ctx_mut();
        assert!(
            ctx.lookup_qualified_function("clock.Clock.tick_by")
                .is_some()
        );
        assert!(ctx.lookup_qualified_function("decoy.unrelated").is_none());
    }
}

#[test]
fn qualified_result_patterns_load_the_same_owners_as_mounts() {
    use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
    let cache = ArchiveCtxCache::new(archive);
    let load = |mount: &str, path: &str| {
        let source = format!(
            r#"@no_implicit_prelude module app;
            {mount}
            fn item(accept: Bool) -> {path}<Int, Text> {{
                if accept {{ {path}.Ok(42) }} else {{ {path}.Err("invalid") }}
            }}
            fn main() {{
                match item(true) {{
                    {path}.Ok(amount) => print(amount),
                    {path}.Err(_) => panic("valid item rejected"),
                }}
                match item(false) {{
                    {path}.Err(message) => print(message),
                    {path}.Ok(_) => panic("invalid item accepted"),
                }}
            }}"#
        );
        let app = Parser::new(&source).parse_module().unwrap();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        codegen.initialize();
        let counts = cache
            .apply_lazy_with_types(&mut codegen, &app, &[])
            .unwrap();
        assert!(
            counts.0 > 0 && counts.0 < archive.module_count(),
            "{path}: {counts:?}"
        );
        // Builtin constructor slots alone cannot prove the declaration was imported.
        assert!(
            codegen.type_origin_modules().iter().any(|(name, owner)| {
                name == "Result" && owner.as_deref() == Some("core.base.result")
            }),
            "{path} lost the declaring module"
        );
        counts
    };
    let mounted = load("mount core.base.result.Result;", "Result");
    let renamed = load("mount core.base.result.{Result as Answer};", "Answer");
    let qualified = load("", "core.base.result.Result");
    assert_eq!(renamed, mounted);
    assert_eq!(qualified, mounted);
}

#[test]
fn pattern_segments_are_not_calls_but_an_independent_bare_call_is_retained() {
    use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
    use verum_vbc::{
        archive::ArchiveBuilder,
        codegen::{CodegenConfig, VbcCodegen},
    };

    let mut builder = ArchiveBuilder::new();
    for (owner, source) in [
        (
            "meter.samples",
            "module meter.samples;
            public type Gauge is Reading(Int) | Missing;
            public type Packet is { public gauge: Gauge };",
        ),
        (
            "meter.stats",
            "module meter.stats; public fn samples() -> Int { 42 }",
        ),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let unit = VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&ast)
            .unwrap();
        builder.add_module(owner, &unit, &[]).unwrap();
    }
    let archive = builder.finish();
    let cache = ArchiveCtxCache::new(&archive);
    // Exercise the loader before source binding. Only the pattern names
    // Gauge and Reading. A separate bare request names the sibling function.
    for (extra, called) in [("", false), ("fn probe() -> Int { samples() }", true)] {
        let source = format!(
            "module app;
             fn read(packet: meter.samples.Packet) -> Int {{
                 match packet.gauge {{ meter.samples.Gauge.Reading(n) => n, _ => 0 }}
             }}
             {extra}"
        );
        let app = Parser::new(&source).parse_module().unwrap();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
        let (loaded, _) = cache
            .apply_lazy_with_types(&mut codegen, &app, &[])
            .unwrap();
        assert_eq!(loaded, 1 + usize::from(called));
        let reading = codegen
            .ctx_mut()
            .lookup_qualified_function("Gauge.Reading")
            .unwrap();
        assert!(reading.variant_tag.is_some() && reading.param_count == 1);
        assert_eq!(
            codegen
                .lookup_archive_function_name("meter.stats.samples")
                .is_some(),
            called
        );
    }
}

#[test]
fn real_base64_decoder_survives_unrelated_error_constructors() {
    use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};
    use verum_vbc::interpreter::Interpreter;
    let source = format!(
        r#"{}
// Import registries can contain unrelated errors with these variant names.
type OtherEncodingError is InvalidLength | InvalidPadding | InvalidByte;
fn probe() -> Int {{
    let bytes = decode(&"c2FsdA==").unwrap();
    assert_eq(bytes.len(), 4);
    assert_eq(bytes[0], 115);
    assert_eq(bytes[1], 97);
    assert_eq(bytes[2], 108);
    assert_eq(bytes[3], 116);
    let error = match decode(&"a") {{ Result.Err(error) => error, _ => panic("accepted invalid length") }};
    match error.kind {{ Base64ErrorKind.InvalidLength => 42, _ => -1 }}
}}
"#,
        include_str!("../../../core/encoding/base64.vr")
            .replace("module core.encoding.base64;", "module core.encoding.decoder;")
    );
    let mut ast = Parser::new(&source)
        .parse_module()
        .expect("real decoder parses");
    // Encoder allocation APIs are outside this decoder's dependency closure.
    ast.items.retain(|item| {
        !matches!(&item.kind,
            verum_ast::decl::ItemKind::Function(function)
                if function.name.name.starts_with("encode")
        )
    });
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive()
        .expect("decoder requires the declarations of Result, Formatter, List and Text");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("core.encoding.decoder").with_strict_codegen());
    codegen.initialize();
    codegen.register_builtin_variants();
    codegen.register_stdlib_constants();
    codegen.register_stdlib_intrinsics();
    codegen.register_runtime_io_functions();
    verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(archive)
        .apply_lazy_with_types(&mut codegen, &ast, &[]).unwrap();
    codegen.collect_protocol_definitions(&ast);
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.mark_user_defined_types(&ast);
    codegen.resolve_pending_imports();
    codegen.compile_pending_default_methods().unwrap();
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    let entry = module.find_function_by_name("core.encoding.decoder.probe").unwrap();
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
}

/// An invalid descriptor takes the archived FromResidual error path without
/// any live sockets. Naming From in the caller would itself retain the method.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn archived_residual_retains_only_the_matching_from_application() {
    use verum_vbc::{
        codegen::{CodegenConfig, VbcCodegen},
        interpreter::Interpreter,
        module::qualify_module_name,
        types::{TypeId, TypeRef},
    };

    let app = Parser::new(
        r#"
module app;
mount core.net.shutdown.tcp_listener_from_raw_fd;
mount core.sys.common.FileDesc;
fn main() -> Int {
    // SAFETY: negative descriptor cannot reference an existing listener.
    if unsafe { tcp_listener_from_raw_fd(FileDesc.from_raw(-1)) }.is_err() { 73 } else { 0 }
}
"#,
    )
    .parse_module()
    .unwrap();
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app").with_strict_codegen());
    codegen.initialize();
    codegen.register_builtin_variants();
    codegen.register_stdlib_constants();
    codegen.register_stdlib_intrinsics();
    codegen.register_runtime_io_functions();
    verum_compiler::archive_ctx_loader::ArchiveCtxCache::new(archive)
        .apply_lazy_with_types(&mut codegen, &app, &[])
        .unwrap();
    codegen.collect_protocol_definitions(&app);
    codegen.collect_unit_declarations(&[&app]).unwrap();
    codegen.mark_user_defined_types(&app);
    codegen.resolve_pending_imports();
    codegen.compile_pending_default_methods().unwrap();
    codegen.compile_module_items(&app).unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();

    let declared = |path: &str| {
        module
            .types
            .iter()
            .find(|ty| {
                let owner = ty
                    .origin_module
                    .and_then(|id| module.get_string(id))
                    .unwrap_or(&module.name);
                module.get_string(ty.name).is_some_and(|name| qualify_module_name(owner, name) == path)
            })
            .expect(path)
    };
    let protocol = declared("core.base.protocols.From");
    let receiver = TypeRef::Concrete(declared("core.io.protocols.StreamError").id);
    let method = module
        .strings
        .lookup("static:core.base.protocols.From.from")
        .unwrap();
    let select = |input| {
        let application = TypeRef::instantiated(protocol.id, [input]);
        module.try_applied_bound_method(&receiver, method, 1, Some(&application), &[])
    };
    let (id, args) = select(receiver.clone()).unwrap().unwrap();
    assert_eq!(args.as_slice(), std::slice::from_ref(&receiver));
    assert!(protocol.blanket_implementations.iter().any(|row| {
        row.methods.contains(&id.0)
            && row
                .source_implementation
                .as_ref()
                .is_some_and(|source| source.origin_module() == "core.base.protocols")
    }));
    let wrong = select(TypeRef::Concrete(TypeId::BOOL)).expect_err("unrelated input");
    assert!(wrong.contains("no static implementation"), "{wrong}");

    let entry = module.find_function_by_name("app.main").unwrap();
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
}

#[test]
fn print_keeps_private_calls_of_supplemental_list_cleanup() {
    use verum_vbc::{
        Instruction,
        mono::{
            InstantiationGraph, MonoPhaseConfig, MonomorphizationPhase,
            discover_call_instantiations, program_instantiations,
        },
    };
    let module = mounted_print_archive();
    let chain = ["drop", "clear", "free_buffer", "truncate"].map(|member| {
        let selector = format!("core.collections.list.List.{member}");
        let function = module.find_function_by_name(&selector).expect(&selector);
        let body = module.get_function(function).expect(&selector);
        assert!(body.has_source_body && body.has_definition(), "{selector}");
        assert_eq!(module.get_string(body.name), Some(selector.as_str()));
        (function, selector)
    });
    let requests = program_instantiations(&module, None).expect("executable roots");
    let mut phase = MonomorphizationPhase::new(MonoPhaseConfig {
        use_stdlib: false,
        use_cache: false,
        ..Default::default()
    });
    let output = phase.execute(module, &requests).expect("specialize implicit cleanup").module;
    let entry = output.find_function_by_name("main").expect("program entry");
    let reach = verum_vbc::reachability::analyze_with_roots(&output, &[entry.0]).unwrap();

    let instructions = |function: &verum_vbc::module::FunctionDescriptor| {
        let start = function.bytecode_offset as usize;
        let body = &output.bytecode[start..start + function.bytecode_length as usize];
        verum_vbc::bytecode::decode_instructions(body).expect("compiled instruction stream")
    };

    // Specialization may also retain receipts for dead functions. Determine
    // the required List.drop witnesses from the reachable destruction sites,
    // independently of the order (or presence) of their specialized bodies.
    let mut cleanup = InstantiationGraph::new();
    for function in output
        .functions
        .iter()
        .filter(|f| reach.reachable_ids.contains(&f.id.0))
    {
        for op in instructions(function) {
            if matches!(
                op,
                Instruction::DropTyped { .. } | Instruction::HeapSlot { .. }
            ) {
                discover_call_instantiations(
                    &output,
                    std::slice::from_ref(&op),
                    function.func_id_base,
                    &mut cleanup,
                )
                .expect("implicit cleanup site");
            }
        }
    }
    let required = cleanup
        .get_instantiations(chain[0].0)
        .expect("reachable List destruction");
    assert!(!required.is_empty());
    for request in required {
        let args = &request.type_args;
        let [drop, clear, _, _] = chain.each_ref().map(|(generic, selector)| {
            let id = output
                .specialized_function_id(*generic, args)
                .unwrap_or_else(|| panic!("missing {selector} for {args:?}"));
            assert!(
                reach.reachable_ids.contains(&id.0),
                "unreachable {selector} for {args:?}"
            );
            let body = output.get_function(id).expect("specialized cleanup body");
            let mut calls = InstantiationGraph::new();
            discover_call_instantiations(
                &output,
                &instructions(body),
                body.func_id_base,
                &mut calls,
            )
            .expect("specialized cleanup calls");
            calls
        });
        // A second caller cannot mask a missing edge in the cleanup chain.
        for (caller, (generic, selector)) in
            [(&drop, &chain[1]), (&drop, &chain[2]), (&clear, &chain[3])]
        {
            assert!(
                caller
                    .all_instantiations()
                    .iter()
                    .any(|target| target.function_id == *generic && target.type_args == *args),
                "missing call to {selector} for {args:?}"
            );
        }
    }
}


#[test]
fn inherited_default_dependencies_are_loaded_without_explicit_extension_mounts() {
    use verum_compiler::single_module::compile_module_with_stdlib;
    use verum_vbc::codegen::CodegenConfig;

    let compile = |text: &str| {
        let ast = Parser::new(text).parse_module().unwrap();
        compile_module_with_stdlib(&ast, CodegenConfig::new("client.lazy"), false)
    };
    // Neither entry mentions the extension, its method or the callee. Both
    // inherited methods must nevertheless have bodies for protocol dispatch.
    let stream = r#"
        mount core.base.Maybe;
        mount core.async.stream.Stream;
        mount core.async.poll.Poll;
        mount core.async.waker.Context;
        type Probe is { eof: Bool };
        implement Stream for Probe {
            type Item = Int;
            fn poll_next(&mut self, _cx: &mut Context) -> Poll<Maybe<Int>> {
                Poll.Ready(Maybe.None)
            }
        }
        fn main() {
            let source = Probe { eof: true };
            let bounds = source.size_hint();
        }
    "#;
    let future = r#"
        mount core.async.future.Future;
        mount core.async.poll.Poll;
        mount core.async.waker.Context;
        type Job is { item: Int };
        implement Future for Job {
            type Output = ();
            fn poll(&mut self, _cx: &mut Context) -> Poll<()> {
                Poll.Ready(())
            }
        }
        fn main() { let child = Job { item: 7 }; }
    "#;
    for (input, dependency) in [(stream, "Deque.with_capacity"), (future, "noop_waker")] {
        let module = compile(input).unwrap();
        assert!(module.functions.iter().any(|function| {
            function.bytecode_length > 0 && module.strings.get(function.name)
                .is_some_and(|name| name == dependency || name.ends_with(&format!(".{dependency}")))
        }), "missing executable dependency {dependency}");
    }

    let broken = stream.replace("source.size_hint()", "source.missing_dependency()");
    let error = compile(&broken).expect_err("an absent method must remain an error");
    assert!(error.to_string().contains("missing_dependency"), "{error}");
}

#[test]
fn nested_match_and_loop_local_bindings_do_not_trigger_archive_fanout() {
    let baseline = modules_loaded(
        r#"
        fn main() {
            let mut i = 0;
            while i < 2 {
                let zzz_a = i + 1;
                i = zzz_a;
            }
            match Maybe.Some(1) {
                Some(zzz_b) => {
                    let zzz_c = zzz_b + 1;
                    print(f"{zzz_c}");
                }
                None => {}
            }
        }
        "#,
    );
    let shadowed_stdlib_names = modules_loaded(
        r#"
        fn main() {
            let mut i = 0;
            while i < 2 {
                let cfg = i + 1;
                i = cfg;
            }
            match Maybe.Some(1) {
                Some(cb) => {
                    let config = cb + 1;
                    print(f"{config}");
                }
                None => {}
            }
        }
        "#,
    );
    assert_eq!(
        shadowed_stdlib_names, baseline,
        "local bindings inside nested match/while blocks (cfg, cb, config) must be subtracted from archive wanted-names (baseline={baseline}, got={shadowed_stdlib_names})"
    );
}
