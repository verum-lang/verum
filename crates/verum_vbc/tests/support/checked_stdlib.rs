// The executor is a partial source image. Check the declarations that supply
// pure signatures in their real modules, with their direct dependencies.
// Unselected functions are never granted evidence by name. Serialization
// must still reject any new unchecked supplier added to the image.
pub(super) fn check_pure_declarations(units: &mut [verum_ast::Module]) {
    check_pure_declarations_for_target(units, verum_ast::cfg::TargetConfig::macos_aarch64());
}

pub(super) fn check_pure_declarations_for_target(
    units: &mut [verum_ast::Module],
    target: verum_ast::cfg::TargetConfig,
) {
    use verum_ast::{
        ItemKind,
        cfg::CfgEvaluator,
        decl::{ImplItemKind, MountTreeKind},
        source_signature::needs_pure_write_evidence as supplies_purity,
    };
    use verum_common::{List, Text};
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};

    let cfg = CfgEvaluator::with_config(target.clone());
    let mut registry = ModuleRegistry::new();
    let mut selected = List::new();
    for (index, unit) in units.iter().enumerate() {
        let Some(owner) = unit.items.iter().find_map(|item| match &item.kind {
            ItemKind::Module(m) if m.items.is_none() => Some(m.name.as_str()),
            _ => None,
        }) else {
            continue;
        };
        let types: &[&str] = match owner {
            "core.async.task" => &["BlockingJob"],
            "core.async.executor" => &["SetOutput"],
            "core.collections.list" => &["List"],
            "core.sys.common" => &["OSError"],
            "core.sys.error" => &["OSErrorKind"],
            "core.sys.darwin.errno" | "core.sys.windows.winerror" | "core.intrinsics.platform" => &[],
            _ => continue,
        };
        let mut projection = unit.clone();
        projection.items.retain_mut(|item| {
            cfg.should_include_item(item)
                && match &mut item.kind {
                    ItemKind::Const(_) => matches!(owner, "core.sys.darwin.errno" | "core.sys.windows.winerror"),
                    ItemKind::Type(decl) => types.contains(&decl.name.as_str()),
                    ItemKind::Function(f) => {
                        supplies_purity(f)
                            || (owner == "core.async.executor"
                                && f.name.as_str() == "read_blocking_output")
                    }
                    ItemKind::Impl(decl) => {
                        decl.items.retain(|entry| {
                            matches!(&entry.kind,
                    ImplItemKind::Function(f) if supplies_purity(f))
                        });
                        !decl.items.is_empty()
                    }
                    ItemKind::Mount(m) => {
                        owner == "core.sys.error"
                            || (owner == "core.sys.common"
                                && matches!(&m.tree.kind,
                    MountTreeKind::Nested { prefix, .. } if prefix.last_segment_name() == "error"))
                    }
                    _ => false,
                }
        });
        if projection.items.is_empty() {
            continue;
        }
        let path = ModulePath::from_str(owner);
        let id = registry.allocate_id();
        let mut info = ModuleInfo::new(
            id,
            path.clone(),
            projection.clone(),
            unit.file_id,
            Text::new(),
        );
        info.exports =
            extract_exports_from_module(&projection, id, &path).expect("fixture exports");
        registry.register(info);
        selected.push((index, Text::from(owner), projection));
    }

    for (index, owner, module) in selected {
        let mut checker = verum_types::TypeChecker::new();
        checker.set_cfg_target(target.clone());
        checker.set_current_cog("core");
        checker.set_current_module_path(owner.as_str());
        checker.set_module_registry_direct(registry.clone());
        checker.register_primitives();
        checker.register_builtins();
        let mut errors = List::new();
        let preparation = checker.with_prepared_module(&module, |checker| {
            errors.extend(checker.check_prepared_module_bodies(&module));
        });
        errors.extend(preparation);
        errors.extend(checker.take_deferred_errors());
        let diagnostics = checker.diagnostic_sources();
        assert!(diagnostics.is_empty(), "{owner}: {diagnostics:?}");
        assert!(errors.is_empty(), "{owner}: {errors:?}");
        checker.commit_resolved_call_targets(&mut units[index]);
    }
}
