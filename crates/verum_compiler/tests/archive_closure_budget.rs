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
