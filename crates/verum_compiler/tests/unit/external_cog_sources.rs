//! T1637: registered source cogs must participate in ordinary project checking.
//! These exercise the real compiler loader and checker with isolated source trees;
//! they do not stand in for publication, installation, or executable acceptance.

use super::CompilationPipeline;
use crate::{CompilerOptions, Session, VerifyMode};
use std::path::{Path, PathBuf};
use tempfile::TempDir;
use verum_common::Text;
use verum_modules::cog_resolver::CogResolver;

#[test]
fn dependency_namespace_reaches_both_source_loader_and_registry() {
    use verum_modules::{ModuleId, ModuleLoader, ModulePath};
    for from_lockfile in [false, true] {
        let root = tempfile::tempdir().unwrap();
        let local_root = root.path().join("local");
        let dependency_root = root.path().join("dependency");
        write(&local_root.join("math/item.vr"), "public fn value() -> Int { 1 }");
        write(&dependency_root.join("item.vr"), "public fn value() -> Bool { true }");
        let mut session = Session::new(CompilerOptions {
            input: local_root.join("main.vr"),
            check_only: true,
            ..Default::default()
        });
        if from_lockfile {
            session.register_cog_dependencies(vec![("math".into(), "1".into(), dependency_root)]);
        } else {
            let mut resolver = CogResolver::new();
            resolver.register_cog("math", "1", dependency_root);
            session.set_cog_resolver(resolver);
        }
        let local = ModuleLoader::new(local_root).with_cog_name("core")
            .load_and_parse(&ModulePath::from_str("core.math.item"), ModuleId::new(100)).unwrap();
        let external = session.create_module_loader()
            .load_and_parse(&ModulePath::from_str("math.item"), ModuleId::new(101)).unwrap();
        let registry = session.module_registry();
        let mut registry = registry.write();
        registry.set_cog_name("core");
        registry.register(local);
        registry.register(external);
        assert_eq!(registry.get_by_path("core.math.item").unwrap().id, ModuleId::new(100));
        assert_eq!(registry.get_by_path("math.item").unwrap().id, ModuleId::new(101));
    }
}

struct Fixture {
    directory: TempDir,
    consumer: PathBuf,
    dependency: PathBuf,
}

fn write(path: &Path, source: &str) {
    std::fs::create_dir_all(path.parent().expect("source parent")).unwrap();
    std::fs::write(path, source).unwrap();
}

impl Fixture {
    fn new() -> Self {
        let directory = tempfile::tempdir().unwrap();
        let consumer = directory.path().join("consumer-checkout");
        let dependency = directory.path().join("downloaded-package");
        write(
            &consumer.join("verum.toml"),
            "[cog]\nname = \"consumer\"\nversion = \"0.1.0\"\n",
        );
        write(
            &consumer.join("src/main.vr"),
            "module consumer.main;\nmount greeting.lib.{answer};\nfn main() -> Int { answer() }\n",
        );
        write(
            &dependency.join("Verum.toml"),
            "[cog]\nname = \"greeting\"\nversion = \"1.2.3\"\n",
        );
        write(
            &dependency.join("src/lib.vr"),
            "module greeting.lib;\npublic fn answer() -> Int { 42 }\nfn secret() -> Int { 9 }\n",
        );
        Self {
            directory,
            consumer,
            dependency,
        }
    }

    fn session(&self, root: PathBuf) -> Session {
        let mut session = Session::new(CompilerOptions {
            input: self.consumer.join("src/main.vr"),
            output: self.directory.path().join("output"),
            verify_mode: VerifyMode::Runtime,
            check_only: true,
            ..Default::default()
        });
        let mut resolver = CogResolver::new();
        resolver.register_cog("greeting", "1.2.3", root);
        session.set_cog_resolver(resolver);
        session
    }
}

#[test]
fn source_directory_loads_the_declared_public_function() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .load_external_cog_modules()
        .expect("valid source cog");
    assert!(pipeline.modules.contains_key(&Text::from("greeting.lib")));
    let registry = pipeline.session.module_registry();
    let guard = registry.read();
    let module = guard
        .get_by_path("greeting.lib")
        .expect("registered library");
    assert!(module.exports.contains("answer"));
}

#[test]
fn package_directory_does_not_add_a_src_module_segment() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.clone());
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .load_external_cog_modules()
        .expect("valid archive layout");
    assert!(pipeline.modules.contains_key(&Text::from("greeting.lib")));
    assert!(
        !pipeline
            .modules
            .contains_key(&Text::from("greeting.src.lib"))
    );
}

#[test]
fn dependency_does_not_publish_its_private_function() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline.load_external_cog_modules().unwrap();
    let registry = pipeline.session.module_registry();
    let guard = registry.read();
    let module = guard.get_by_path("greeting.lib").unwrap();
    assert!(module.exports.contains("answer"), "positive public control");
    assert!(
        !module.exports.contains("secret"),
        "private item crossed cog boundary"
    );
}

#[test]
fn missing_registered_source_directory_is_an_error() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.directory.path().join("missing"));
    let result = CompilationPipeline::new_check(&mut session).load_external_cog_modules();
    assert!(
        result.is_err(),
        "registered missing package was silently skipped"
    );
}

#[test]
fn malformed_dependency_source_is_an_error() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/lib.vr"),
        "public fn answer( {\n",
    );
    let mut session = fixture.session(fixture.dependency.join("src"));
    let result = CompilationPipeline::new_check(&mut session).load_external_cog_modules();
    assert!(
        result.is_err(),
        "invalid package source was silently skipped"
    );
}

#[test]
fn colliding_dependency_module_files_are_an_error() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/lib/mod.vr"),
        "public fn different() -> Int { 7 }\n",
    );
    let mut session = fixture.session(fixture.dependency.join("src"));
    let result = CompilationPipeline::new_check(&mut session).load_external_cog_modules();
    assert!(
        result.is_err(),
        "lib.vr and lib/mod.vr silently chose one module"
    );
}

#[test]
fn project_check_uses_the_registered_dependency_signature() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .expect("project check completed");
    assert_eq!(result.user_errors, 0, "{}", session.format_diagnostics());

    write(
        &fixture.consumer.join("src/main.vr"),
        "module consumer.main;\nmount greeting.lib.{answer};\nfn main() -> Bool { answer() }\n",
    );
    let mut session = fixture.session(fixture.dependency.join("src"));
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .expect("negative project check completed");
    assert!(
        result.user_errors > 0,
        "dependency return type was not checked"
    );
    assert!(
        !session.format_diagnostics().contains("E402"),
        "dependency was not loaded"
    );
}

#[test]
fn isolated_project_probe_keeps_dependencies_and_leaves_parent_symbols_alone() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .ensure_project_type_checked()
        .expect("project probe completed");
    assert!(
        !pipeline.session.has_errors(),
        "{}",
        pipeline.session.format_diagnostics()
    );
    assert!(
        pipeline.modules.is_empty(),
        "probe populated parent module state"
    );
    assert!(
        pipeline
            .session
            .module_registry()
            .read()
            .get_by_path("greeting.lib")
            .is_none()
    );
}

#[test]
fn source_loader_leaves_precompiled_cogs_to_the_archive_path() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let mut resolver = CogResolver::new();
    resolver.register_cog_vbca(
        "compiled",
        "1.0.0",
        fixture.directory.path().join("compiled.vbca"),
    );
    session.set_cog_resolver(resolver);
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .load_external_cog_modules()
        .expect("archive handled by its own path");
    assert!(pipeline.modules.is_empty());
}

#[test]
fn module_loader_uses_the_same_package_source_root() {
    let fixture = Fixture::new();
    let session = fixture.session(fixture.dependency.clone());
    let mut loader = session.create_module_loader();
    loader
        .load_module(
            &verum_modules::ModulePath::from_str("greeting.lib"),
            verum_modules::ModuleId::new(0),
        )
        .expect("lazy and eager loading agree on package src/");
}

#[test]
fn reloading_the_same_source_cog_is_idempotent() {
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline.load_external_cog_modules().unwrap();
    pipeline
        .load_external_cog_modules()
        .expect("same physical source is not a collision");
    assert_eq!(pipeline.project_modules.len(), 1);
}

#[test]
fn an_empty_source_cog_is_not_a_successful_load() {
    let fixture = Fixture::new();
    std::fs::remove_file(fixture.dependency.join("src/lib.vr")).unwrap();
    let mut session = fixture.session(fixture.dependency.join("src"));
    assert!(
        CompilationPipeline::new_check(&mut session)
            .load_external_cog_modules()
            .is_err()
    );
}

#[test]
fn unreadable_text_in_a_dependency_is_a_load_error() {
    let fixture = Fixture::new();
    std::fs::write(fixture.dependency.join("src/lib.vr"), [0xff, 0xfe]).unwrap();
    let mut session = fixture.session(fixture.dependency.join("src"));
    assert!(
        CompilationPipeline::new_check(&mut session)
            .load_external_cog_modules()
            .is_err()
    );
}

#[test]
fn canonical_manifest_keeps_project_check_and_probe_enabled() {
    let fixture = Fixture::new();
    std::fs::rename(
        fixture.consumer.join("verum.toml"),
        fixture.consumer.join("Verum.toml"),
    )
    .unwrap();
    let mut session = fixture.session(fixture.dependency.clone());
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    assert!(pipeline.input_belongs_to_a_cog());
    let result = pipeline
        .check_project()
        .expect("canonical manifest project check");
    assert_eq!(
        result.user_errors,
        0,
        "{}",
        pipeline.session.format_diagnostics()
    );
    assert!(pipeline.modules.contains_key(&Text::from("consumer.main")));
    assert_eq!(
        result.files_checked, 2,
        "both project and dependency were checked"
    );
}

#[test]
fn project_check_refuses_a_private_dependency_mount() {
    let fixture = Fixture::new();
    write(
        &fixture.consumer.join("src/main.vr"),
        "module consumer.main;\nmount greeting.lib.{secret};\nfn main() -> Int { secret() }\n",
    );
    let mut session = fixture.session(fixture.dependency.clone());
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .unwrap();
    assert!(result.user_errors > 0, "private function was accepted");
    let diagnostics = session.format_diagnostics();
    assert!(
        diagnostics.contains("E401") && diagnostics.contains("secret"),
        "{diagnostics}"
    );
    assert!(
        !diagnostics.contains("E402"),
        "module must be available: {diagnostics}"
    );
}

#[test]
fn dependency_body_errors_keep_the_physical_source_path() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/lib.vr"),
        "module greeting.lib;\npublic fn answer() -> Int { 42 }\nfn invalid() -> Bool { 1 }\n",
    );
    let mut session = fixture.session(fixture.dependency.clone());
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .unwrap();
    assert!(result.user_errors > 0, "dependency bodies were not checked");
    assert!(
        session
            .format_diagnostics()
            .contains("downloaded-package/src/lib.vr"),
        "{}",
        session.format_diagnostics()
    );
}

fn assert_nested_src_modules_remain_distinct(package_root: bool) {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/util.vr"),
        "module greeting.util;\npublic fn outer() -> Int { 40 }\n",
    );
    write(
        &fixture.dependency.join("src/src/util.vr"),
        "module greeting.src.util;\npublic fn nested() -> Int { 2 }\n",
    );
    write(
        &fixture.consumer.join("src/main.vr"),
        "module consumer.main;\nmount greeting.util.{outer};\nmount greeting.src.util.{nested};\nfn main() -> Int { outer() + nested() }\n",
    );
    let registered_root = if package_root {
        fixture.dependency.clone()
    } else {
        fixture.dependency.join("src")
    };
    let mut session = fixture.session(registered_root.clone());
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .load_external_cog_modules()
        .expect("the source root and its src submodule must not collide");
    for name in ["greeting.util", "greeting.src.util"] {
        assert!(pipeline.modules.contains_key(&Text::from(name)), "{name}");
    }

    let session = fixture.session(registered_root.clone());
    let mut loader = session.create_module_loader();
    for name in ["greeting.util", "greeting.src.util"] {
        loader
            .load_module(
                &verum_modules::ModulePath::from_str(name),
                verum_modules::ModuleId::new(0),
            )
            .expect("lazy loading must use the same module identities");
    }

    let mut session = fixture.session(registered_root);
    let result = CompilationPipeline::new_check(&mut session)
        .check_project()
        .expect("project checking must preserve nested src module names");
    assert_eq!(result.user_errors, 0, "{}", session.format_diagnostics());
    assert_eq!(result.files_checked, 4);
}

#[test]
fn package_root_preserves_a_nested_src_module() {
    assert_nested_src_modules_remain_distinct(true);
}

#[test]
fn explicit_source_root_preserves_a_nested_src_module() {
    assert_nested_src_modules_remain_distinct(false);
}

#[test]
fn project_entry_with_two_dependency_mains_keeps_the_root_declaration() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/main.vr"),
        "module greeting.main; fn main() -> Int { 72 }",
    );
    let second = fixture.directory.path().join("another-package");
    write(
        &second.join("src/main.vr"),
        "module other.main; fn main() -> Int { 93 }",
    );
    let mut session = fixture.session(fixture.dependency.clone());
    let mut resolver = session.cog_resolver().unwrap().clone();
    resolver.register_cog("other", "1.2.3", second);
    session.set_cog_resolver(resolver);
    session.options_mut().check_only = false;
    CompilationPipeline::new_interpreter(&mut session)
        .run_interpreter(Default::default())
        .expect("run the project entry");
    assert_eq!(session.take_exit_code(), Some(42));
}

#[test]
fn malformed_or_ambiguous_root_cannot_delegate_entry_to_a_dependency() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/main.vr"),
        "module greeting.main; fn main() {}",
    );
    for (declarations, error) in [
        ("fn helper() {}", "No main function in the project entry source"),
        ("fn main() {} fn main() {}", "ambiguous entry point"),
    ] {
        write(
            &fixture.consumer.join("src/main.vr"),
            &format!("module consumer.main; {declarations}"),
        );
        let mut session = fixture.session(fixture.dependency.clone());
        let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
        let file = pipeline.phase_load_source().unwrap();
        let entry = pipeline.phase_parse(file).unwrap();
        pipeline.load_external_cog_modules().unwrap();
        assert!(
            pipeline
                .project_main_name(&entry)
                .unwrap_err()
                .to_string()
                .contains(error)
        );
    }
}

#[test]
fn project_argument_entry_excludes_program_name_and_dependency_mains() {
    let fixture = Fixture::new();
    write(
        &fixture.dependency.join("src/main.vr"),
        "module greeting.main; fn main() -> Int { 93 }",
    );
    for (parameter, count) in [("List<Text>", Some(2)), ("Int", None), ("List<Int>", None)] {
        let body = if count.is_some() { "rows.len()" } else { "42" };
        write(
            &fixture.consumer.join("src/main.vr"),
            &format!("module consumer.main; mount core.collections.list.List; mount core.text.text.Text;\n\
                    fn main(rows: {parameter}) -> Int {{ {body} }}"),
        );
        let mut session = fixture.session(fixture.dependency.clone());
        session.options_mut().check_only = false;
        let result = CompilationPipeline::new_interpreter(&mut session)
            .run_interpreter(["".into(), "два".into()].into_iter().collect());
        if let Some(expected) = count {
            result.expect("the exact selected main must receive both arguments");
            assert_eq!(session.take_exit_code(), Some(expected));
        } else {
            let error = result.unwrap_err().to_string();
            assert!(error.contains("No main function found"), "{parameter}: {error}");
            assert_eq!(session.take_exit_code(), None);
        }
    }
}

#[test]
fn t5582_single_file_cog_skips_redundant_probe_and_multi_file_aborts_on_sibling_error() {
    // 1. Single-file cog: has_unchecked_project_modules() is false for BOTH `dir/src` and `dir/src/main.vr`.
    let single = tempfile::tempdir().unwrap();
    write(
        &single.path().join("verum.toml"),
        "[cog]\nname = \"solo\"\nversion = \"0.1.0\"\n",
    );
    write(
        &single.path().join("src/main.vr"),
        "fn main() -> Int { 73 }\n",
    );
    for input in [single.path().join("src"), single.path().join("src/main.vr")] {
        let mut session = Session::new(CompilerOptions {
            input,
            verify_mode: VerifyMode::Runtime,
            ..Default::default()
        });
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        assert!(
            !pipeline.has_unchecked_project_modules().unwrap(),
            "single-file cog must skip redundant throwaway check_project probe"
        );
        pipeline.ensure_project_type_checked().unwrap();
    }

    // 2. Root `mod.vr` alongside `src/main.vr` MUST still trigger the project probe.
    let with_root_mod = tempfile::tempdir().unwrap();
    write(
        &with_root_mod.path().join("verum.toml"),
        "[cog]\nname = \"rooted\"\nversion = \"0.1.0\"\n",
    );
    write(&with_root_mod.path().join("mod.vr"), "public fn root_val() -> Int { 1 }\n");
    write(
        &with_root_mod.path().join("src/main.vr"),
        "fn main() -> Int { 0 }\n",
    );
    {
        let mut session = Session::new(CompilerOptions {
            input: with_root_mod.path().join("src/main.vr"),
            verify_mode: VerifyMode::Runtime,
            ..Default::default()
        });
        let pipeline = CompilationPipeline::new_check(&mut session);
        assert!(
            pipeline.has_unchecked_project_modules().unwrap(),
            "root mod.vr beside src/ must keep project probe enabled"
        );
    }

    // 3. Multi-file cog with a type error in sibling `src/helper.vr` MUST trigger
    // the probe AND return Err immediately via `abort_if_errors()`.
    let multi = tempfile::tempdir().unwrap();
    write(
        &multi.path().join("verum.toml"),
        "[cog]\nname = \"duo\"\nversion = \"0.1.0\"\n",
    );
    write(
        &multi.path().join("src/main.vr"),
        "module duo.main;\nfn main() -> Int { 0 }\n",
    );
    write(
        &multi.path().join("src/helper.vr"),
        "module duo.helper;\npublic fn bad() -> Int { \"not an int\" }\n",
    );
    {
        let mut session = Session::new(CompilerOptions {
            input: multi.path().join("src/main.vr"),
            verify_mode: VerifyMode::Runtime,
            ..Default::default()
        });
        let mut pipeline = CompilationPipeline::new_check(&mut session);
        assert!(pipeline.has_unchecked_project_modules().unwrap());
        let err = pipeline.ensure_project_type_checked();
        assert!(
            err.is_err(),
            "sibling type error must fail ensure_project_type_checked early via abort_if_errors"
        );
        assert!(pipeline.session.has_errors());
        let formatted = pipeline.session.format_diagnostics();
        assert!(
            !formatted.contains("E402"),
            "sibling error must be a real type mismatch, not missing prelude: {formatted}"
        );
        assert!(
            formatted.contains("E400") || formatted.contains("mismatch") || formatted.contains("Int"),
            "expected type mismatch diagnostic from helper.vr: {formatted}"
        );
    }

    // 4. External source cog dependency MUST still trigger the project probe.
    let fixture = Fixture::new();
    let mut session = fixture.session(fixture.dependency.join("src"));
    let pipeline = CompilationPipeline::new_check(&mut session);
    assert!(
        pipeline.has_unchecked_project_modules().unwrap(),
        "external source cog must keep project probe enabled"
    );
}
