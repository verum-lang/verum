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
use verum_vbc::archive::VbcArchive;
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

#[test]
fn unused_private_mount_does_not_inflate_archive_load() {
    let Some(cache) = shared_runtime_cache() else {
        // Skip when compiled with VERUM_NO_AUTO_PRECOMPILE and no archive override.
        return;
    };

    let no_mount = parse_module("fn main() { print(\"hello\"); }\n");
    let unused_mount = parse_module(
        "mount core.base.maybe.{Maybe};\nmount core.collections.list.{List};\nfn main() { print(\"hello\"); }\n",
    );
    let glob_unused = parse_module("mount core.*;\nfn main() { print(\"hello\"); }\n");

    let mut cg_none = VbcCodegen::with_config(CodegenConfig::new("t0753_none"));
    let (entries_none, fns_none) = cache
        .apply_lazy_with_types(&mut cg_none, &no_mount, &[])
        .expect("apply_lazy_with_types (no mount)");

    let mut cg_unused = VbcCodegen::with_config(CodegenConfig::new("t0753_unused"));
    let (entries_unused, fns_unused) = cache
        .apply_lazy_with_types(&mut cg_unused, &unused_mount, &[])
        .expect("apply_lazy_with_types (unused mount)");

    let mut cg_glob = VbcCodegen::with_config(CodegenConfig::new("t0753_glob"));
    let (entries_glob, fns_glob) = cache
        .apply_lazy_with_types(&mut cg_glob, &glob_unused, &[])
        .expect("apply_lazy_with_types (glob unused)");

    assert_eq!(
        entries_unused, entries_none,
        "unused private mounts must decode the same archive entries as mount-free code (got {entries_unused} vs {entries_none})"
    );
    assert_eq!(
        fns_unused, fns_none,
        "unused private mounts must keep the same archive functions as mount-free code (got {fns_unused} vs {fns_none})"
    );
    assert_eq!(
        entries_glob, entries_none,
        "mount core.*; with no stdlib refs must decode the same archive entries as mount-free code (got {entries_glob} vs {entries_none})"
    );
    assert_eq!(
        fns_glob, fns_none,
        "mount core.*; with no stdlib refs must keep the same archive functions as mount-free code (got {fns_glob} vs {fns_none})"
    );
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
