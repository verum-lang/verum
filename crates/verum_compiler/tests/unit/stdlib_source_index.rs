use super::*;

#[cfg(feature = "embed-stdlib-source")]
#[path = "../support/test_process.rs"]
mod test_process;

#[cfg(feature = "embed-stdlib-source")]
#[test]
fn paths_preserve_file_identity_and_module_order() {
    let index =
        StdlibModuleIndex::from_source_paths("π/a\nb.vr\0x/mod.vr\0mod.vr\0x.vr\0π/a\nb.vr\0");
    assert_eq!(
        index.all_modules(),
        ["core", "core.x", "core.x", "core.π.a\nb"]
    );
    assert_eq!(index.file_to_module("x/mod.vr"), Some("core.x"));
    assert_eq!(index.file_to_module("x.vr"), Some("core.x"));
    assert_eq!(index.module_to_file("core.x"), Some("x.vr"));
    assert_eq!(index.module_to_file("core.π.a\nb"), Some("π/a\nb.vr"));
    assert_eq!(index.module_to_file("core.missing"), None);
    assert!(StdlibModuleIndex::from_source_paths("").is_empty());
}

#[cfg(feature = "embed-stdlib-source")]
#[test]
fn listing_precedes_source_loading_and_matches_the_filtered_archive() {
    use crate::embedded_stdlib::{get_embedded_stdlib, source_reader_initialized};

    // Other library tests read sources. Observe both process-wide OnceLocks
    // in a fresh process and require proof the exact test actually ran.
    const CHILD: &str = "VERUM_TEST_STDLIB_SOURCE_DIRECTORY";
    const MARKER: &str = "source-directory-compared";
    if std::env::var_os(CHILD).is_none() {
        let result = test_process::command!(
            listing_precedes_source_loading_and_matches_the_filtered_archive
        )
        .env(CHILD, "1")
        .output()
        .unwrap();
        let stderr = Text::from_utf8_lossy(&result.stderr);
        assert!(
            result.status.success() && stderr.contains(MARKER),
            "{stderr}"
        );
        return;
    }

    assert!(!source_reader_initialized());
    if SOURCE_PATHS.is_empty() {
        check_vbc_fallback();
        assert!(!source_reader_initialized());
        assert!(get_embedded_stdlib().is_none());
    } else {
        let index = get_module_index().expect("source directory");
        let listed = index.all_modules();
        assert!(!listed.is_empty());
        assert_eq!(index.module_to_file("core"), Some("mod.vr"));
        assert_eq!(index.file_to_module("mod.vr"), Some("core"));
        let user = verum_ast::Module::new(
            List::new(),
            verum_ast::FileId::dummy(),
            verum_ast::span::Span::dummy(),
        );
        crate::stdlib_reachability::compute_reachable_stdlib_modules(&user).expect("dep graph");
        assert!(
            !source_reader_initialized(),
            "name lookup opened source texts"
        );

        let archive = get_embedded_stdlib().expect("actual filtered source archive");
        assert!(source_reader_initialized());
        let mut paths: List<_> = archive.file_paths().collect();
        paths.sort_unstable();
        assert!(
            SOURCE_PATHS
                .split_terminator('\0')
                .eq(paths.iter().copied())
        );
        let mut expected = List::with_capacity(archive.file_count());
        let mut primary = Map::with_capacity(archive.file_count());
        for path in paths {
            let module = file_path_to_module_path(path);
            assert_eq!(index.file_to_module(path), Some(module.as_str()), "{path}");
            let selected = primary.entry(Text::from(module.as_str())).or_insert(path);
            assert_eq!(index.module_to_file(&module), Some(*selected), "{module}");
            expected.push(module);
        }
        expected.sort_unstable();
        assert_eq!(listed, expected.as_slice());
        assert!(index.module_source(archive, "core").is_some());
    }
    eprintln!("{MARKER}");
}

#[cfg_attr(not(feature = "embed-stdlib-source"), test)]
fn check_vbc_fallback() {
    let Some(archive) = crate::embedded_stdlib_vbc::get_runtime_archive() else {
        assert!(get_module_index().is_none());
        return;
    };
    let mut names: List<_> = archive
        .index
        .iter()
        .map(|entry| entry.name.clone())
        .collect();
    names.sort_unstable();
    names.dedup();
    let index = get_module_index().expect("VBC-only directory");
    assert_eq!(index.all_modules(), names.as_slice());
    assert!(index.by_file.is_empty() && index.by_module.is_empty());
}
