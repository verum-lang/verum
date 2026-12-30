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
    // Build the import filter from the very same declarations that will be
    // checked. A partial roster and a complete mounted source must agree on
    // which suppliers exist, irrespective of the order of compilation units.
    let keep_function = |owner: &str, f: &verum_ast::FunctionDecl| {
        supplies_purity(f)
            || (owner == "core.intrinsics.runtime.text"
                && matches!(
                    f.name.as_str(),
                    "text_copy" | "text_byte_len" | "text_capacity" | "text_as_bytes"
                ))
            || (owner == "core.async.executor" && f.name.as_str() == "read_blocking_output")
    };
    fn owner_of(unit: &verum_ast::Module) -> verum_common::Maybe<&str> {
        unit.items.iter().find_map(|item| match &item.kind {
            ItemKind::Module(m) if m.items.is_none() => Some(m.name.as_str()),
            _ => None,
        })
    }
    let mut suppliers: verum_common::Map<&str, verum_common::Set<&str>> = Default::default();
    for unit in units.iter() {
        let Some(owner) = owner_of(unit) else {
            continue;
        };
        if !matches!(
            owner,
            "core.intrinsics.memory"
                | "core.intrinsics.arithmetic"
                | "core.intrinsics.runtime.text"
        ) {
            continue;
        }
        let names = suppliers.entry(owner).or_default();
        for item in &unit.items {
            if let ItemKind::Function(f) = &item.kind
                && cfg.should_include_item(item)
                && keep_function(owner, f)
            {
                names.insert(f.name.as_str());
            }
        }
    }
    for (index, unit) in units.iter().enumerate() {
        let Some(owner) = owner_of(unit) else {
            continue;
        };
        let types: &[&str] = match owner {
            "core.async.task" => &["BlockingJob"],
            "core.async.executor" => &["SetOutput"],
            "core.base.protocols" => &["Clone"],
            "core.base.result" => &["Result", "Cause", "DefectInfo"],
            "core.base.memory" => &["Heap"],
            "core.base.panic" => &["Location"],
            "core.intrinsics.type_info" => &[],
            "core.text.char" => &["GeneralCategory"],
            "core.base.maybe" => &["Maybe"],
            "core.base.primitives" | "core.intrinsics.arithmetic" => &[],
            "core.text.text" => &["Text"],
            "core.intrinsics.runtime.text" => &[],
            "core.collections.list" => &["List"],
            "core.collections.slice" | "core.intrinsics.memory" => &[],
            "core.collections.deque" => &["Deque"],
            "core.time.duration" => &["Duration"],
            "core.sys.common" => &["OSError"],
            "core.sys.error" => &["OSErrorKind"],
            "core.sys.darwin.errno"
            | "core.sys.linux.errno"
            | "core.sys.windows.winerror"
            | "core.intrinsics.platform" => &[],
            _ => continue,
        };
        let imports_prelude = unit
            .items
            .iter()
            .any(|item| verum_ast::prelude::is_injected_prelude_mount(item, unit.file_id));
        let needs_cause = owner == "core.base.result"
            && unit
                .items
                .iter()
                .any(|item| matches!(&item.kind, ItemKind::Type(t) if t.name.as_str() == "Cause"));
        let mut projection = unit.clone();
        projection.items.retain_mut(|item| {
            if imports_prelude && verum_ast::prelude::is_injected_prelude_mount(item, unit.file_id) {
                return false;
            }
            if owner == "core.base.protocols" && !matches!(item.kind, ItemKind::Type(_)) {
                return false;
            }
            cfg.should_include_item(item)
                && match &mut item.kind {
                    // Check conversions against the selected unit constants
                    // from their source, including the duration scales.
                    ItemKind::Const(decl) => matches!(
                        owner,
                        "core.sys.darwin.errno" | "core.sys.linux.errno"
                            | "core.sys.windows.winerror" | "core.time.duration"
                    ) || (owner == "core.sys.common" && decl.name.as_str() == "PAGE_SIZE"),
                    ItemKind::Type(decl) => types.contains(&decl.name.as_str()),
                    ItemKind::Function(f) => keep_function(owner, f),
                    ItemKind::Impl(decl) => {
                        decl.items.retain(|entry| {
                            matches!(&entry.kind,
                    ImplItemKind::Function(f) if supplies_purity(f))
                        });
                        !decl.items.is_empty()
                    }
                    ItemKind::Mount(m) => {
                        // Cause.is_empty also needs the recursive owner's payload types.
                        if needs_cause {
                            if let MountTreeKind::Nested { prefix, trees } = &mut m.tree.kind {
                                let required = match prefix.last_segment_name() {
                                    "memory" => "Heap",
                                    "maybe" => "Maybe",
                                    _ => return false,
                                };
                                trees.retain(|child| matches!(&child.kind,
                                    MountTreeKind::Path(path) if path.last_segment_name() == required));
                                return !trees.is_empty();
                            }
                            return false;
                        }
                        if owner == "core.intrinsics.arithmetic" {
                            return matches!(&m.tree.kind,
                                MountTreeKind::Path(path) if path.last_segment_name() == "Maybe");
                        }
                        // Keep original leaves, aliases and source spans. Never
                        // manufacture an import for a missing body or supplier.
                        if matches!(owner, "core.base.primitives" | "core.collections.slice" | "core.text.text") {
                            let MountTreeKind::Nested { prefix, trees } = &mut m.tree.kind else {
                                return false;
                            };
                            let Some((&path, names)) = suppliers.iter().find(|(name, _)| {
                                prefix.segments.iter().map(|segment| match segment {
                                    verum_ast::ty::PathSegment::Name(id) => id.as_str(),
                                    _ => "",
                                }).eq(name.split('.'))
                            }) else { return false };
                            let allowed = matches!((owner, path),
                                ("core.base.primitives", "core.intrinsics.arithmetic")
                                | ("core.collections.slice" | "core.text.text", "core.intrinsics.memory")
                                | ("core.text.text", "core.intrinsics.runtime.text"));
                            if !allowed {
                                return false;
                            }
                            trees.retain(|child| matches!(&child.kind, MountTreeKind::Path(leaf)
                                if leaf.is_single() && names.contains(&leaf.last_segment_name())));
                            return !trees.is_empty();
                        }
                        // OSError.kind returns the separately re-exported type.
                        // Its implementation calls the grouped error helpers.
                        owner == "core.sys.error"
                            || (owner == "core.sys.common"
                                && match &m.tree.kind {
                                    MountTreeKind::Path(path) => path.last_segment_name() == "OSErrorKind",
                                    MountTreeKind::Nested { prefix, .. } => prefix.last_segment_name() == "error",
                                    _ => false,
                                })
                    }
                    _ => false,
                }
        });
        if !projection
            .items
            .iter()
            .any(|item| !matches!(item.kind, ItemKind::Mount(_) | ItemKind::Module(_)))
        {
            continue;
        }
        selected.push((index, Text::from(owner), projection));
    }

    // A roster may mention a module but retain no checked declarations.
    // Resolve implicit imports against the completed projections, so unit
    // order cannot change which method bodies the checker sees.
    let has_primitives = selected
        .iter()
        .any(|(_, name, _)| name.as_str() == "core.base.primitives");
    let has_maybe = selected.iter().any(|(_, name, module)| {
        name.as_str() == "core.base.maybe"
            && module.items.iter().any(
                |item| matches!(&item.kind, ItemKind::Type(decl) if decl.name.as_str() == "Maybe"),
            )
    });
    for (index, name, projection) in &mut selected {
        let owner = name.as_str();
        let unit = &units[*index];
        if verum_ast::prelude::implicit_prelude_path(unit).is_some()
            || unit
                .items
                .iter()
                .any(|item| verum_ast::prelude::is_injected_prelude_mount(item, unit.file_id))
        {
            // Duration saturation uses the selected Int bound methods.
            if owner == "core.time.duration" && has_primitives {
                let header = verum_fast_parser::FastParser::new()
                    .parse_module_str("mount core.base.primitives.*;", unit.file_id)
                    .expect("primitive implementation import");
                projection.items.extend(header.items);
            }
            if owner == "core.text.text"
                && projection.items.iter().any(|item| matches!(&item.kind,
                    ItemKind::Impl(decl) if matches!(&decl.kind, verum_ast::decl::ImplKind::Protocol { protocol, .. } if protocol.to_string() == "Clone")))
            {
                let header = verum_fast_parser::FastParser::new()
                    .parse_module_str("mount core.base.protocols.Clone;", unit.file_id)
                    .expect("prelude protocol import");
                projection.items.extend(header.items);
            }
            if has_maybe
                && matches!(
                    owner,
                    "core.text.text"
                        | "core.collections.list"
                        | "core.collections.slice"
                        | "core.base.primitives"
                        | "core.time.duration"
                )
            {
                let header = verum_fast_parser::FastParser::new()
                    .parse_module_str("mount core.base.maybe.Maybe;", unit.file_id)
                    .expect("prelude Maybe import");
                projection.items.extend(header.items);
            }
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
        info.exports = extract_exports_from_module(projection, id, &path).expect("fixture exports");
        registry.register(info);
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
