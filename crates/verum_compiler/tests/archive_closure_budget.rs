//! Regression tests for `T0753`: unused private mounts, `Maybe` matches,
//! scalar f-strings, and demand-gated primary-entry retention must keep
//! archive loading bounded without losing required operator/Display impls.

use std::path::PathBuf;
use std::sync::OnceLock;
use verum_ast::FileId;
use verum_compiler::archive_ctx_loader::ArchiveCtxCache;
use verum_compiler::embedded_stdlib_vbc::get_runtime_archive;
use verum_fast_parser::VerumParser;
use verum_lexer::Lexer;
use verum_vbc::archive::{ArchiveBuilder, VbcArchive};
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

fn shared_runtime_cache() -> Option<&'static ArchiveCtxCache<'static>> {
    static CACHE: OnceLock<Option<ArchiveCtxCache<'static>>> = OnceLock::new();
    CACHE
        .get_or_init(|| {
            if let Some(embedded) = get_runtime_archive() {
                return Some(ArchiveCtxCache::new(embedded));
            }
            let path = PathBuf::from(std::env::var_os("VERUM_TEST_RUNTIME_ARCHIVE")?);
            let archive: &'static VbcArchive = Box::leak(Box::new(
                verum_vbc::archive::read_archive_from_file(&path)
                    .expect("read VERUM_TEST_RUNTIME_ARCHIVE"),
            ));
            let sidecar = path.with_extension("symbol_graph");
            if let Ok(bytes) = std::fs::read(&sidecar)
                && let Some(cache) = ArchiveCtxCache::with_baked_symbol_graph(archive, bytes)
            {
                return Some(cache);
            }
            Some(ArchiveCtxCache::new(archive))
        })
        .as_ref()
}

fn parse_module(src: &str) -> verum_ast::Module {
    let file_id = FileId::new(1);
    let lexer = Lexer::new(src, file_id);
    let parser = VerumParser::new();
    parser
        .parse_module(lexer, file_id)
        .expect("valid Verum test source")
}

fn assert_no_imports(cache: &ArchiveCtxCache<'_>, source: &str) -> (VbcCodegen, verum_ast::Module) {
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
    let app = parse_module(source);
    let modules = cache
        .apply_lazy_with_types(&mut cg, &app, &[])
        .expect("load archive on demand");
    // The returned pair counts function modules and type modules, not bodies.
    assert_eq!(modules, (0, 0), "{source}");
    assert_eq!(cg.function_count(), 0, "{source}");
    (cg, app)
}

#[test]
fn unused_private_mount_does_not_inflate_archive_load() {
    let Some(cache) = shared_runtime_cache() else {
        // Skip when compiled with VERUM_NO_AUTO_PRECOMPILE and no archive override.
        return;
    };
    for source in [
        "fn main() { print(\"hello\"); }",
        "mount core.base.maybe.{Maybe}; mount core.collections.list.{List}; fn main() { print(\"hello\"); }",
        "mount core.*; fn main() { print(\"hello\"); }",
    ] {
        assert_no_imports(cache, source);
    }
}

// These names deliberately collide with direct VBC operations. Keep this
// regression runnable even when the host has no baked runtime archive.
fn output_archive() -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    for (owner, source) in [
        (
            "core.io.stdio",
            r#"
            public fn print(s: Text) {}
            public fn println(s: Text) {}
            public fn eprint(s: Text) {}
            public fn eprintln(s: Text) {}
            public fn dbg(n: Int) -> Int { n }
            "#,
        ),
        (
            "support",
            r#"
            public fn emit(s: Text) {}
            public fn message() -> Text { "hello" }
            public type Sink is ();
            implement Sink { public fn print(&self) {} }
            public fn sink() -> Sink { Sink }
            "#,
        ),
        // Expose an exact selector requested by the formatting pass without
        // requiring any of the other entries to depend on the formatter.
        ("Formatter", "public fn fmt() {}"),
    ] {
        let module = VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&parse_module(source))
            .expect("compile archive provider");
        builder.add_module(owner, &module, &[]).unwrap();
    }
    builder.finish()
}

#[test]
fn direct_output_calls_emit_debug_print_without_importing_namesakes() {
    let archive = output_archive();
    let cache = ArchiveCtxCache::new(&archive);
    for (source, expected) in [
        ("fn main() { print(\"hello\"); }", 1),
        ("fn main() { println(\"hello\"); }", 1),
        ("fn main() -> Int { dbg(42) }", 1),
        ("fn print() -> Int { 42 } fn main() -> Int { print() }", 0),
    ] {
        let (mut cg, app) = assert_no_imports(&cache, source);
        cg.collect_unit_declarations(&[&app]).unwrap();
        cg.resolve_pending_imports();
        cg.compile_module_items(&app).unwrap();
        let module = cg.finalize_module().unwrap();
        let main = module
            .get_function(module.find_function_by_name("app.main").unwrap())
            .unwrap();
        let start = main.bytecode_offset as usize;
        let code = &module.bytecode[start..start + main.bytecode_length as usize];
        let prints = verum_vbc::bytecode::decode_instructions(code)
            .unwrap()
            .iter()
            .filter(|op| matches!(op, verum_vbc::Instruction::DebugPrint { .. }))
            .count();
        assert_eq!(prints, expected, "{source}");
    }
}

// T6373. Exercise the checked script pipeline, including the type registry
// attached to the implicit main, rather than the untyped archive API below.
#[test]
fn checked_script_output_keeps_only_the_entry_for_direct_operands() {
    use verum_compiler::api::compile_script_to_vbc;
    use verum_vbc::{Instruction, bytecode::decode_instructions};

    for source in [
        r#"println(f"hello, script {6}");"#,
        r#"let n = 6; println(f"hello, script {n}");"#,
        r#"let word = "hello, script"; println(f"{word} 6");"#,
        r#"let msg: Text = "hello, script 6"; println(msg);"#,
        r#"let n: Int = 5; let other = n; print(f"hello, script {other + 1}");"#,
    ] {
        let module = compile_script_to_vbc(source).unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(module.functions.len(), 1, "{source}");
        assert!(module.global_ctors.is_empty(), "{source}");
        let entry = &module.functions[0];
        let start = entry.bytecode_offset as usize;
        let code = &module.bytecode[start..start + entry.bytecode_length as usize];
        let ops = decode_instructions(code).unwrap();
        assert_eq!(
            ops.iter().filter(|op| matches!(op, Instruction::DebugPrint { .. })).count(),
            1,
            "{source}"
        );
    }
    assert!(compile_script_to_vbc(r#"println(f"{missing_name}");"#).is_err());
}

#[test]
fn checked_subscript_keeps_implicit_index_for_maps_only_when_demanded() {
    use verum_compiler::api::compile_script_to_vbc;
    use verum_vbc::interpreter::Interpreter;

    // No explicit .index call or wildcard mount may supply the missing root.
    for (source, keyed, expected) in [
        (
            "fn main() -> Int { let offsets: [Int; 2] = [13, 89]; offsets[1] }",
            false,
            89,
        ),
        (
            r#"
            mount core.collections.map.Map;
            fn main() -> Int {
                let mut scores: Map<Int, Int> = Map.new();
                scores.insert(73, 123);
                scores.insert(-1, 27);
                scores.insert(0, 13);
                scores[73] + scores[-1] + scores[0]
            }
            "#,
            true,
            163,
        ),
    ] {
        let module = compile_script_to_vbc(source).unwrap_or_else(|e| panic!("{source}: {e}"));
        let kept = module.functions.iter().any(|function| {
            function.has_source_body && function.bytecode_length > 1
                && module.get_string(function.name).is_some_and(|name|
                    name == "Map.index" || name.ends_with(".Map.index"))
        });
        assert_eq!(kept, keyed, "{source}: unexpected Map.index retention");
        let entry = module.find_function_by_name("main")
            .or_else(|| module.find_function_by_unique_bare_suffix("main")).unwrap();
        let mut vm = Interpreter::new(module.into());
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected));
    }
}

#[test]
fn checked_formatting_preserves_scalar_calls_shadowing_and_text_ownership() {
    use verum_compiler::api::compile_script_to_vbc;
    use verum_vbc::{
        deserialize::deserialize_module_validated, interpreter::Interpreter,
        serialize::serialize_module,
    };

    let module = compile_script_to_vbc(
        r#"
        fn number(n: Int) -> Int { n + 1 }
        fn main() -> Text {
            let n = "long text binding";
            let message = { let n = 5; f"value {number(n)}" };
            f"{n} {message} {n}"
        }
        "#,
    ).unwrap();
    assert_eq!(module.functions.len(), 2);
    let bytes = serialize_module(&module).unwrap();
    let restored = deserialize_module_validated(&bytes).unwrap();
    let entry = restored.find_function_by_name("main")
        .or_else(|| restored.find_function_by_unique_bare_suffix("main"))
        .unwrap();
    let mut vm = Interpreter::new(restored.into());
    let value = vm.execute_function_with_args(entry, &[]).unwrap();
    assert_eq!(
        vm.state.read_text(value).as_deref(),
        Some("long text binding value 6 long text binding")
    );
}

// T6383: go through the checker and the implicit prelude, then require a real
// executable body for the selected owner. No numeric-text peer is a root.
fn assert_checked_integer_import(source: &str, expected: i64) {
    use verum_compiler::api::compile_script_to_vbc;
    use verum_vbc::interpreter::Interpreter;

    let module = compile_script_to_vbc(source).expect("checked integer import");
    let has_body = |name: &str| {
        module.functions.iter().any(|function| {
            module.get_string(function.name) == Some(name) && function.bytecode_length != 0
        })
    };
    assert!(has_body("core.math.integers.gcd"));
    assert!(!has_body("core.text.numeric.modular.gcd"));
    assert!(!has_body("core.text.numeric.rational.gcd"));
    let entry = module
        .find_function_by_name("main")
        .or_else(|| module.find_function_by_unique_bare_suffix("main"))
        .unwrap();
    let mut vm = Interpreter::new(module.into());
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected));
}

#[test]
fn checked_private_function_import_does_not_admit_a_namesake_as_a_root() {
    use verum_compiler::api::compile_script_to_vbc;

    assert_checked_integer_import(
        r#"
        mount core.math.integers.{gcd};
        fn main() -> Int { gcd(54, 24) }
        "#,
        6,
    );

    let wrong_owner = r#"
        mount core.text.numeric.modular.{gcd};
        fn main() -> Int { gcd(54, 24) }
    "#;
    assert!(compile_script_to_vbc(wrong_owner).is_err());
}

#[test]
fn checked_private_alias_keeps_the_local_function_and_shadowing_parameter() {
    assert_checked_integer_import(
        r#"
        mount core.math.integers.{gcd as greatest};
        fn gcd(a: Int, b: Int) -> Int { a + b }
        fn pick(greatest: Int) -> Int { greatest }
        fn main() -> Int { greatest(54, 24) + gcd(1, 2) + pick(5) }
        "#,
        14,
    );
}

#[test]
fn output_call_pruning_keeps_selected_bindings_and_argument_dependencies() {
    let archive = output_archive();
    let cache = ArchiveCtxCache::new(&archive);
    for (source, required) in [
        (r#"mount core.io.stdio.*; fn main() { print("x"); }"#, "core.io.stdio.print"),
        (r#"mount core.io.stdio.{println}; fn main() { println("x"); }"#, "core.io.stdio.println"),
        (r#"fn main() { print("x"); } mount support.emit as print;"#, "support.emit"),
        (r#"fn main() { core.io.stdio.print("x"); }"#, "core.io.stdio.print"),
        (r#"fn main() { let output = print; print("x"); }"#, "core.io.stdio.print"),
        ("mount support.sink; fn main() { sink().print(); }", "support.Sink.print"),
        (r#"fn main() { eprint("x"); }"#, "core.io.stdio.eprint"),
        (r#"fn main() { eprintln("x"); }"#, "core.io.stdio.eprintln"),
        ("mount support.message; fn main() { print(message()); }", "support.message"),
        ("mount support.message; fn main() { dbg(message()); }", "support.message"),
        (r#"mount support.message; fn main() { println(f"{message()}"); }"#, "support.message"),
        (r#"fn main() { print(f"{1 + 2}"); }"#, "Formatter.fmt"),
    ] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
        let (entries, _) = cache
            .apply_lazy_with_types(&mut cg, &parse_module(source), &[])
            .expect("load selected archive bodies");
        assert!(entries > 0 && cg.function_count() > 0, "{source}");
        assert!(
            cg.ctx_mut()
                .lookup_qualified_function(required)
                .is_some_and(|info| info.has_source_body),
            "{source} lost {required}",
        );
    }
}

#[test]
fn output_formatting_in_a_sibling_seeds_only_its_formatter() {
    let archive = output_archive();
    let cache = ArchiveCtxCache::new(&archive);
    let app = parse_module("module app; fn main() {}");
    let sibling = VerumParser::new()
        .parse_module_str(
            r#"module app.tools; public fn show() { print(f"{1 + 2}"); }"#,
            FileId::new(2),
        )
        .unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
    let (entries, _) = cache
        .apply_lazy_with_types(&mut cg, &app, &[sibling.into()])
        .unwrap();
    assert_eq!(entries, 1, "only the implicit formatter is required");
    assert!(cg.ctx_mut().lookup_qualified_function("Formatter.fmt").is_some());
    assert!(cg.ctx_mut().lookup_qualified_function("core.io.stdio.print").is_none());
}

#[test]
fn public_reexport_mount_remains_eagerly_admitted() {
    let Some(cache) = shared_runtime_cache() else {
        return;
    };
    let reexport = parse_module("public mount core.base.maybe.{Maybe};\nfn main() {}\n");

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("t0753_pub_reexport"));
    let (entries, fns) = cache
        .apply_lazy_with_types(&mut cg, &reexport, &[])
        .expect("public re-export loads cleanly");
    assert!(
        entries > 0 || fns > 0,
        "public mount re-export must still seed archive loading for downstream consumers"
    );
}

#[test]
fn maybe_match_and_scalar_fstring_stay_bounded_without_pulling_collections() {
    let Some(cache) = shared_runtime_cache() else {
        return;
    };
    let prog = parse_module(
        r#"
        fn main() {
            let x: Maybe<Int> = Some(41);
            match x {
                Some(v) => print(f"{v + 1}"),
                None => {},
            }
        }
        "#,
    );

    let mut cg = VbcCodegen::with_config(CodegenConfig::new("t0753_maybe_fstring"));
    let (entries, fns) = cache
        .apply_lazy_with_types(&mut cg, &prog, &[])
        .expect("apply_lazy_with_types (maybe + fstring)");

    // Demand-gated primary-entry retention + narrowed CORE_FMT_TYPES must keep
    // the closure far below the legacy 5,500+ function / 255-module blow-up.
    eprintln!(
        "[t0753] maybe+fstring: entries={entries}, fns={fns}"
    );
    assert!(
        entries <= 30,
        "Maybe match + scalar f-string decoded too many archive entries: {entries}"
    );
    assert!(
        fns <= 1500,
        "Maybe match + scalar f-string kept too many archive functions: {fns}"
    );
}

#[test]
fn mount_core_glob_with_list_matches_precise_mount_budget() {
    let Some(cache) = shared_runtime_cache() else {
        return;
    };
    let glob_list = parse_module(
        "mount core.*;\nfn main() { let mut xs: List<Int> = List.new(); xs.push(3); print(f\"{xs.len()}\"); }\n",
    );
    let precise_list = parse_module(
        "mount core.collections.list.{List};\nfn main() { let mut xs: List<Int> = List.new(); xs.push(3); print(f\"{xs.len()}\"); }\n",
    );

    let mut cg_glob = VbcCodegen::with_config(CodegenConfig::new("t0828_glob_list"));
    let (e_glob, f_glob) = cache
        .apply_lazy_with_types(&mut cg_glob, &glob_list, &[])
        .expect("apply_lazy_with_types (glob list)");

    let mut cg_prec = VbcCodegen::with_config(CodegenConfig::new("t0828_precise_list"));
    let (e_prec, f_prec) = cache
        .apply_lazy_with_types(&mut cg_prec, &precise_list, &[])
        .expect("apply_lazy_with_types (precise list)");

    eprintln!(
        "[t0828] glob_list: entries={e_glob}, fns={f_glob} | precise_list: entries={e_prec}, fns={f_prec}"
    );
    assert!(
        e_glob <= e_prec + 2,
        "mount core.*; decoded {e_glob} entries vs {e_prec} for precise mount"
    );
    assert!(
        f_glob <= f_prec + 50,
        "mount core.*; kept {f_glob} fns vs {f_prec} for precise mount"
    );
}

#[test]
fn numeric_fields_do_not_seed_unrelated_archive_initializers() {
    let Some(cache) = shared_runtime_cache() else {
        return;
    };
    let demand = |source: &str| {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("numeric_fields"));
        cache.apply_lazy_with_types(&mut cg, &parse_module(source), &[]).unwrap()
    };
    for source in [
        "public fn main() -> Int { Int.MIN }",
        "fn upper() -> UInt64 { UInt64.MAX } fn width() -> Int { UInt32.BITS }",
        "fn epsilon() -> Float32 { Float32.EPSILON } fn pi() -> Float { Float.PI }",
        "fn edge() -> ISize { ISize.MIN } public fn main() -> Int { edge() as Int }",
    ] {
        assert_eq!(demand(source), (0, 0), "{source}");
    }
    for source in [
        "fn probe() -> Int { core.base.primitives.Int.MIN }",
        "mount core.base.primitives.Int64 as UInt32; fn probe() -> UInt32 { UInt32.MAX }",
        "fn probe(x: UInt32) -> UInt32 { x.wrapping_add(x) }",
    ] {
        assert_ne!(demand(source), (0, 0), "{source}");
    }
}

#[test]
fn a_context_signature_retains_its_mounted_owner_before_body_codegen() {
    let mut builder = ArchiveBuilder::new();
    let provider = VbcCodegen::with_config(CodegenConfig::new("library.services"))
        .compile_module(&parse_module("public context Meter { fn sample()->Int; }"))
        .unwrap();
    builder
        .add_module("library.services", &provider, &[])
        .unwrap();
    let archive = builder.finish();
    let cache = ArchiveCtxCache::new(&archive);
    assert_no_imports(&cache, "mount library.services.Meter; fn main() {}");
    for source in [
        "mount library.services.Meter; fn read()->Int using [Meter as sensor] { sensor.sample() }",
        "mount library.services.Meter; fn read()->Int using [sensor:Meter] { sensor.sample() }",
        "mount library.services.{Meter as Source}; fn read()->Int using [Source as sensor] { sensor.sample() }",
        "mount library.services.Meter; fn read()->Int using [Meter] { 0 }",
        "mount library.services.*; fn read()->Int using [Meter as sensor] { sensor.sample() }",
        "mount library.services.Meter; fn read()->Int using [!Meter] { 0 }",
        "mount library.services.Meter; fn read()->Int using [Meter as sensor] { let Meter = 1; sensor.sample() + Meter }",
    ] {
        let app = parse_module(source);
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
        cache.apply_lazy_with_types(&mut cg, &app, &[]).unwrap();
        cg.collect_unit_declarations(&[&app])
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        cg.resolve_pending_imports();
        cg.compile_module_items(&app)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        let image = cg.finalize_module().unwrap();
        let read = image
            .get_function(image.find_function_by_name("app.read").unwrap())
            .unwrap();
        let start = read.bytecode_offset as usize;
        let bytes = &image.bytecode[start..start + read.bytecode_length as usize];
        let instructions = verum_vbc::bytecode::decode_instructions(bytes).unwrap();
        if source.contains("[!Meter]") {
            assert!(read.contexts.is_empty(), "{source}");
            assert!(instructions.iter().any(|op| matches!(
                op,
                verum_vbc::Instruction::CtxCheckNegative { ctx_type, .. }
                    if image.strings.get(verum_vbc::StringId(*ctx_type)) == Some("library.services.Meter")
            )), "{source}");
            continue;
        }
        if source.contains("sensor.sample()") {
            assert!(instructions.iter().any(|op| matches!(
                op,
                verum_vbc::Instruction::CtxGet { ctx_type, .. }
                    if image.strings.get(verum_vbc::StringId(*ctx_type)) == Some("library.services.Meter")
            )), "{source}");
        }
        assert_eq!(read.contexts.len(), 1, "{source}");
        let key = image.context_names[read.contexts[0].0 as usize];
        assert_eq!(
            image.strings.get(key),
            Some("library.services.Meter"),
            "{source}"
        );
    }

    // A same-named context in another module cannot satisfy this signature.
    for source in [
        "fn read()->Int using [Meter as sensor] { sensor.sample() }",
        "mount library.other.Meter; fn read()->Int using [Meter as sensor] { sensor.sample() }",
        "mount library.services.{Meter as Source}; fn read()->Int using [Meter as sensor] { sensor.sample() }",
    ] {
        let app = parse_module(source);
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
        cache.apply_lazy_with_types(&mut cg, &app, &[]).unwrap();
        let err = cg
            .collect_unit_declarations(&[&app])
            .unwrap_err()
            .to_string();
        assert!(
            err.contains("no declaration for context binding `Meter`"),
            "{source}: {err}"
        );
    }
}

#[test]
fn failed_parallel_wave_reports_archive_order_and_publishes_nothing() {
    use verum_compiler::archive_ctx_loader::CtxLoadError;
    use verum_compiler::symbol_graph_baked::{EncodedFunction, encode};
    use verum_vbc::serialize::serialize_archive_member;

    // Use a baked graph: scanning the broken members to build the graph
    // would stop before reaching the parallel batch decoder under test.
    let owners = ["alpha", "beta", "gamma"];
    let entries = owners.map(|s| s.into());
    let functions = std::array::from_fn::<_, 3, _>(|i| EncodedFunction {
        name: format!("{}.provide_{i}", owners[i]),
        module: i as u32,
        callees: Default::default(),
    });
    let graph = encode(&entries, &functions, &[], &[]);
    let members = std::array::from_fn::<_, 3, _>(|i| {
        let ast = parse_module(&format!("public fn provide_{i}() -> Int {{ {i} }}"));
        let module = VbcCodegen::with_config(CodegenConfig::new(owners[i]))
            .compile_module(&ast)
            .unwrap();
        serialize_archive_member(&module).unwrap()
    });
    let make_archive = |faults: Option<(usize, usize)>| {
        let mut builder = ArchiveBuilder::new();
        for (i, member) in members.iter().enumerate() {
            let mut wire = member.clone();
            if faults.is_some_and(|(inner, _)| inner == i) {
                wire[80] ^= 1; // Bad dependency fingerprint, valid outer fingerprint.
            }
            builder.add_module_data(owners[i], wire, &[]).unwrap();
        }
        let mut archive = builder.finish();
        if let Some((_, outer)) = faults {
            archive.index[outer].content_hash ^= 1;
        }
        archive
    };
    let wanted = || functions.iter().rev().map(|f| f.name.clone()).collect();
    let valid = make_archive(None);
    let clean = ArchiveCtxCache::with_baked_symbol_graph(&valid, graph.clone()).unwrap();

    for threads in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        // Competing tail failures in both orders and a failing publisher.
        for (inner, outer) in [(1, 2), (2, 1), (0, 2)] {
            let broken = make_archive(Some((inner, outer)));
            let expected = inner.min(outer);
            let reason = broken
                .load_module_by_index(expected)
                .unwrap_err()
                .to_string();
            let competing = broken.load_module_by_index(inner.max(outer)).unwrap_err();
            assert_ne!(reason, competing.to_string());
            let cache = ArchiveCtxCache::with_baked_symbol_graph(&broken, graph.clone()).unwrap();

            pool.install(|| {
                assert_eq!(rayon::current_num_threads(), threads);
                let mut cg = VbcCodegen::with_config(CodegenConfig::new("consumer"));
                let before = (cg.function_count(), cg.export_functions().len());
                for _ in 0..2 {
                    let err = cache
                        .apply_lazy_supplemental(&mut cg, wanted())
                        .unwrap_err();
                    let CtxLoadError::ModuleDecode { module, source, .. } = err else {
                        panic!("expected archive member decode failure");
                    };
                    assert_eq!(module, owners[expected]);
                    assert_eq!(source.to_string(), reason);
                    assert_eq!((cg.function_count(), cg.export_functions().len()), before);
                    for f in &functions {
                        assert!(cg.ctx_mut().lookup_function(&f.name).is_none());
                    }
                }
                // A healthy retry on the same code generator must still
                // publish all three bodies, including the earlier donor.
                assert_eq!(clean.apply_lazy_supplemental(&mut cg, wanted()).unwrap(), 3);
                for f in &functions {
                    assert!(cg.ctx_mut().lookup_function(&f.name).is_some());
                }
            });
        }
    }
}
