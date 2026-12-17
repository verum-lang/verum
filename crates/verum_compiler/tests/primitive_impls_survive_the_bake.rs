//! T1068 — a protocol implementation written on a built-in scalar must
//! survive the standard-library build.
//!
//! A `ProtocolImpl` is carried by its TARGET TYPE's `TypeDescriptor`.
//! Built-in scalars are declared nowhere, so no module held a
//! descriptor for `Float` / `Int` / `USize` / `Byte`, and codegen's
//! attach site dropped the impl with no diagnostic: measured on the
//! archive as shipped, 3184 protocol impls across 590 modules and NOT
//! ONE descriptor for any of those four.  In `core/` that is 176
//! `implement P for <scalar>` blocks — Float 41, Int 56, Bool 22,
//! USize 35, Char 12, Byte 10 — none of which reached the registry, so
//! `Float` answered "does not implement `Differentiable`" while
//! `core/math/autodiff.vr:108` declared exactly that.
//!
//! This gates the CARRY, one layer below the end-to-end spec
//! (`vcs/specs/L0-critical/types/bounds/primitive_satisfies_a_stdlib_protocol.vr`):
//! if the descriptor stops being emitted, this fails with the count
//! rather than leaving a language-level symptom to be re-diagnosed.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use verum_common::{List, Text};
use verum_types::core_metadata::CoreMetadata;

/// `<target_root>/precompiled-stdlib/runtime.vbca`, derived the same way
/// `verum_compiler`'s build script derives it (`derive_target_root`):
/// an absolute `CARGO_TARGET_DIR` IS the root, otherwise the workspace
/// `target/`.
fn archive_path() -> PathBuf {
    let root = match std::env::var("CARGO_TARGET_DIR") {
        Ok(d) if Path::new(&d).is_absolute() => PathBuf::from(d),
        _ => Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .join("target"),
    };
    root.join("precompiled-stdlib").join("runtime.vbca")
}

#[test]
fn primitive_impls_survive_the_bake() {
    let path = archive_path();
    // Absence is not a pass.  The build script writes this file on every
    // build of this crate, so a missing archive means the derivation
    // above rotted — say so instead of skipping.
    assert!(
        path.exists(),
        "baked archive not found at {}; the path derivation must track \
         verum_compiler's build script (`derive_target_root`)",
        path.display()
    );
    let archive = verum_vbc::archive::read_archive_from_file(&path).expect("archive reads");
    assert!(archive.is_compressed(), "expected the compressed stdlib");

    let mut carried: List<(Text, usize)> = List::new();
    let mut total_impls = 0usize;
    for (idx, entry) in archive.index.iter().enumerate() {
        let m = archive
            .load_module_by_index(idx)
            .unwrap_or_else(|e| panic!("unreadable module {}: {e}", entry.name));
        for td in m.types.iter() {
            total_impls += td.protocols.len();
            if td.kind != verum_vbc::types::TypeKind::Primitive {
                continue;
            }
            let name = m
                .strings
                .get(td.name)
                .unwrap_or_else(|| panic!("invalid primitive name in module {}", entry.name));
            if !td.protocols.is_empty() {
                carried.push((name.into(), td.protocols.len()));
            }
        }
    }

    // The positive control lives in the same assertion: `total_impls`
    // proves the scan reached the descriptors at all, so an empty
    // `carried` cannot be read as "the archive was unreadable".
    assert!(
        total_impls > 1000,
        "scan found only {total_impls} protocol impls in the whole archive \
         — the reader is broken, not the carry"
    );

    // `core/` writes 41 `implement ... for Float` blocks.  Pinning the
    // exact number would break on every legitimate stdlib edit; pinning
    // "more than none" is what distinguishes carried from dropped.
    for scalar in ["Float", "Int"] {
        let n: usize = carried
            .iter()
            .filter(|(name, _)| name == scalar)
            .map(|(_, c)| *c)
            .sum();
        assert!(
            n > 0,
            "no protocol impl reached `{scalar}` through the bake; \
             carriers found: {carried:?}"
        );
    }
}

fn archived_clients() -> (Arc<CoreMetadata>, impl Fn(&Arc<CoreMetadata>, &str) -> List<Text>) {
    use verum_fast_parser::Parser;
    use verum_types::{TypeChecker, core_metadata::decode_metadata, module_projection::project_modules};

    let sidecar = archive_path().with_file_name("runtime.core_metadata");
    let metadata = Arc::new(decode_metadata(&std::fs::read(sidecar).unwrap()).unwrap());
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    let errors = move |metadata: &Arc<CoreMetadata>, source: &str| {
        let mut program = Parser::new(source).parse_module().unwrap();
        let mut checker = TypeChecker::new_with_core(metadata.clone());
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("main");
        checker.register_primitives();
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&program);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut program);
        let mut errors = List::new();
        let setup = checker.with_prepared_module(&program, |checker| {
            for item in &program.items {
                if let Err(error) = checker.check_item(item) {
                    errors.push(error);
                }
            }
        });
        errors.extend(setup);
        errors.extend(checker.take_deferred_errors());
        errors
            .iter()
            .chain(checker.diagnostic_sources().iter())
            .map(|error| Text::from(error.to_string()))
            .collect::<List<_>>()
    };
    (metadata, errors)
}

#[test]
fn mounted_unit_cases_keep_their_archived_owner() {
    let (metadata, errors) = archived_clients();
    for import in ["mount core.context.scope.Scope;", "mount core.context.*;", ""] {
        let scope = if import.is_empty() { "core.context.scope.Scope" } else { "Scope" };
        let client = format!(
            r#"{import}
            fn use_scope() -> Bool {{
                let inferred = {scope}.Request;
                let bound: {scope} = {scope}.Singleton;
                {scope}.Singleton.name() == bound.name()
                    && {scope}.Request.rank() == inferred.rank()
                    && {scope}.Transient.can_depend_on(bound)
                    && !bound.can_depend_on(inferred)
            }}"#
        );
        let found = errors(&metadata, &client);
        assert!(found.is_empty(), "{client}: {found:?}");
        let missing = client.replace("Request.rank()", "Request.missing_rank()");
        let found = errors(&metadata, &missing);
        assert!(
            found.iter().any(|error| error.contains("missing_rank")
                && error.contains("core.context.scope.Scope")),
            "{missing}: {found:?}"
        );
    }

    // An identical local sum has no right to call the imported implementation.
    let shadow = "mount core.context.scope.Scope as Lifetime;
        type Scope is Singleton | Request | Transient;
        fn local()->Int { Scope.Singleton.rank() }";
    let found = errors(&metadata, shadow);
    assert!(
        found.iter().any(|error| error.contains("rank") && error.contains("main.Scope")),
        "{shadow}: {found:?}"
    );
}

#[test]
fn scalar_callbacks_require_their_selected_synchronous_operations() {
    let (mut metadata, errors) = archived_clients();
    let text_client = |extra: &str, callback: &str| {
        format!(
            r#"mount core.base.maybe.Maybe;
            {extra}
            fn render() -> Text {{
                let text = Maybe.Some(25).map({callback});
                text.unwrap()
            }}"#
        )
    };
    for callback in ["|x| x.to_string()", "|x| x.to_text()"] {
        let found = errors(&metadata, &text_client("", callback));
        assert!(found.is_empty(), "{callback}: {found:?}");
    }
    for (extra, callback) in [
        (
            "async fn delayed(n: Int) -> Text { n.to_text() }",
            "delayed",
        ),
        (
            "async fn delayed(n: Int) -> Int { n }",
            "|x| delayed(x).to_string()",
        ),
        (
            r#"implement Int { async fn to_string(&self) -> Text { "shadow" } }"#,
            "|x| x.to_string()",
        ),
    ] {
        let found = errors(&metadata, &text_client(extra, callback));
        assert!(
            found.iter().any(|error| error.contains("excludes {Async}")),
            "{extra}: {found:?}"
        );
    }

    let comparator = r#"mount core.prelude.*;
        fn order() {
            let mut xs: List<Int> = [3, 1, 2];
            xs.sort_by(|a, b| (*b).cmp(a));
        }"#;
    let accepted = errors(&metadata, comparator);
    assert!(accepted.is_empty(), "{accepted:?}");
    let delayed = comparator
        .replace(
            "fn order()",
            "async fn delayed(n: Int) -> Int { n } fn order()",
        )
        .replace("(*b).cmp(a)", "delayed(*b).cmp(a)");
    let refused = errors(&metadata, &delayed);
    assert!(
        refused.iter().any(|e| e.contains("excludes {Async}")),
        "{refused:?}"
    );

    // Keep the declaration and remove only the receipt for the selected body.
    let inner = Arc::get_mut(&mut metadata).unwrap();
    let descriptor = inner.functions.get(&Text::from("Int.cmp")).unwrap();
    let owner = descriptor
        .origin_module_path
        .as_ref()
        .unwrap_or(&descriptor.module_path);
    let span = descriptor.source_signature.as_ref().unwrap().span;
    let key = (owner.clone(), span.file_id.raw(), span.start, span.end);
    assert!(inner.synchronous_bodies.remove(&key).is_some());
    let refused = errors(&metadata, comparator);
    assert!(
        refused.iter().any(|e| e.contains("excludes {Async}")),
        "{refused:?}"
    );
}
