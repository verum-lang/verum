//! Type-check each source in its lexical namespace, with an isolated local scope.

use verum_ast::cfg::{CfgEvaluator, TargetConfig};
use verum_ast::{ItemKind, Module};
use verum_common::{List, Map, Shared, Text};

pub(crate) type SourceRegistry = Shared<parking_lot::RwLock<ModuleRegistry>>;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;
use verum_vbc::source::select_members;

/// Unit fixtures start with an isolated registry. Production admission
/// registers into the session graph with its existing aliases and sources.
#[cfg(test)]
pub(crate) fn source_registry<'a>(
    sources: impl IntoIterator<Item = (&'a str, &'a str, &'a Module)>,
) -> anyhow::Result<SourceRegistry> {
    let registry = Shared::new(parking_lot::RwLock::new(ModuleRegistry::new()));
    register_sources(&registry, sources)?;
    Ok(registry)
}

pub(crate) fn register_sources<'a>(
    registry: &SourceRegistry,
    sources: impl IntoIterator<Item = (&'a str, &'a str, &'a Module)>,
) -> anyhow::Result<()> {
    register_sources_with_text(registry, sources, |_| None)
}

pub(crate) fn register_sources_with_text<'a>(
    registry: &SourceRegistry,
    sources: impl IntoIterator<Item = (&'a str, &'a str, &'a Module)>,
    source_text: impl Fn(verum_ast::FileId) -> Option<Text>,
) -> anyhow::Result<()> {
    let sources: List<_> = sources.into_iter().collect();
    let mut inline = List::new();
    for (owner, path, module) in &sources {
        collect_inline_sources(owner, path, module, &mut inline);
    }
    let sources: List<_> = sources
        .into_iter()
        .chain(
            inline
                .iter()
                .map(|(owner, path, module)| (owner.as_str(), path.as_str(), module)),
        )
        .collect();
    register_source_entries(registry, &sources, source_text)?;
    let mut registry = registry.write();
    verum_modules::resolve_specific_reexport_kinds(&mut registry)?;
    verum_modules::resolve_glob_reexports(&mut registry)?;
    Ok(())
}

/// Inline bodies participate in the same declaration graph as source files.
/// Ordinary loading and original-source admission share their ownership rules.
pub(crate) fn register_inline_sources(
    registry: &SourceRegistry,
    parent: &str,
    module: &Module,
) -> anyhow::Result<()> {
    let mut inline = List::new();
    collect_inline_sources(parent, parent, module, &mut inline);
    if inline.is_empty() {
        return Ok(());
    }
    let declaring_file = registry.read().get_by_path(parent)
        .filter(|info| info.file_id == module.file_id && info.ast == *module);
    let sources: List<_> = inline
        .iter()
        .map(|(owner, path, module)| (owner.as_str(), path.as_str(), module))
        .collect();
    register_source_entries(registry, &sources, |id| {
        declaring_file.as_ref().filter(|info| info.file_id == id).map(|info| info.source.clone())
    })
}
fn collect_inline_sources(
    owner: &str,
    path: &str,
    module: &Module,
    out: &mut List<(Text, Text, Module)>,
) {
    for item in &module.items {
        if let ItemKind::Module(declaration) = &item.kind
            && let Some(items) = &declaration.items
        {
            let owner: Text = ModulePath::from_str(owner)
                .join(declaration.name.as_str())
                .to_string()
                .into();
            let child = Module {
                items: items.clone(),
                attributes: item.attributes.clone(),
                file_id: module.file_id,
                span: item.span,
            };
            collect_inline_sources(owner.as_str(), path, &child, out);
            out.push((owner, path.into(), child));
        }
    }
}
fn register_source_entries(
    registry: &SourceRegistry,
    sources: &[(&str, &str, &Module)],
    source_text: impl Fn(verum_ast::FileId) -> Option<Text>,
) -> anyhow::Result<()> {
    let indices = unique_source_indices(sources)?;
    let mut registry = registry.write();
    for index in indices {
        let (owner, source, module) = sources[index];
        let existing = registry.get_by_path(owner);
        let id = if let Some(existing) = &existing {
            anyhow::ensure!(
                existing.ast == *module || existing.ast.items.is_empty(),
                "source {source} conflicts with existing declarations for owner {owner}"
            );
            // Completing a forward module preserves its identity, including
            // every exported declaration's source_module reference.
            existing.id
        } else {
            registry.allocate_id()
        };
        let path = ModulePath::from_str(owner);
        // Only this compilation's bytes, or the same already-registered AST,
        // can witness a declaration range. FileIds alone are local to a run.
        let text = source_text(module.file_id).or_else(|| {
            existing.as_ref().filter(|info| info.file_id == module.file_id && !info.ast.items.is_empty())
                .map(|info| info.source.clone())
        }).unwrap_or_default();
        let mut info = ModuleInfo::new(
            id,
            path.clone(),
            module.clone(),
            module.file_id,
            text,
        );
        info.exports = extract_exports_from_module(module, id, &path)?;
        registry.register(info);
    }
    Ok(())
}

/// Multiple distinct source parts need an explicit merge contract. A registry's
/// first-registration-wins behavior must not silently decide their declarations.
fn unique_source_indices<S: AsRef<str>, M: AsRef<Module>>(
    sources: &[(S, S, M)],
) -> anyhow::Result<List<usize>> {
    let mut seen = Map::with_capacity(sources.len());
    let mut entries = List::with_capacity(sources.len());
    for (index, (owner, source, module)) in sources.iter().enumerate() {
        let (owner, source, module) = (owner.as_ref(), source.as_ref(), module.as_ref());
        if let Some(&(previous_source, previous)) = seen.get(&owner) {
            anyhow::ensure!(
                previous_source == source && previous == module,
                "conflicting source parts for owner {owner}: {previous_source} and {source}"
            );
        } else {
            seen.insert(owner, (source, module));
            entries.push(index);
        }
    }
    Ok(entries)
}

/// Apply file and ancestor restrictions before registering declarations or checking bodies.
pub(crate) fn select_source_roster(
    sources: &[(&str, &str, &Module)],
    target: &TargetConfig,
) -> anyhow::Result<List<(Text, Text, Module)>> {
    select_roster(List::from(sources), target, Module::clone)
}

/// Compare the original sources before cfg or derives can hide a conflict.
/// Plan with indices so owned ASTs can move once all header borrows end.
fn select_roster<S: AsRef<str> + Into<Text>, M: AsRef<Module>>(
    sources: List<(S, S, M)>,
    target: &TargetConfig,
    materialize: impl Fn(M) -> Module,
) -> anyhow::Result<List<(Text, Text, Module)>> {
    let mut indices = unique_source_indices(&sources)?;
    let evaluator = CfgEvaluator::with_config(target.clone());
    let mut selections = Map::with_capacity(indices.len());
    for &index in &indices {
        let owner = sources[index].0.as_ref();
        let selection = evaluator
            .source_module_selection(sources[index].2.as_ref(), owner)
            .map_err(|span| anyhow::anyhow!("invalid module @cfg in {owner} at {span:?}"))?;
        selections.insert(owner, selection);
    }
    indices.retain(|&index| {
        let owner = sources[index].0.as_ref();
        let mut enabled = selections[&owner].include;
        let mut ancestor = owner;
        while enabled && let Some((parent, _)) = ancestor.rsplit_once('.') {
            if let Some(selection) = selections.get(&parent) {
                enabled = selection.include && selection.includes_child(&owner[parent.len() + 1..]);
            }
            ancestor = parent;
        }
        enabled
    });
    drop(selections);

    let mut selected = List::with_capacity(indices.len());
    let mut active = indices.into_iter().peekable();
    for (index, (owner, path, module)) in sources.into_iter().enumerate() {
        if active.next_if_eq(&index).is_none() {
            continue;
        }
        let (owner, path): (Text, Text) = (owner.into(), path.into());
        let mut module = materialize(module);
        select_members(&mut module.items, &evaluator)
            .map_err(|span| anyhow::anyhow!("invalid @cfg in {owner} ({path}) at {span:?}"))?;
        selected.push((owner, path, module));
    }
    Ok(selected)
}

/// Select active members before expanding derives for source registration and checking.
pub(crate) fn prepare_source_module(
    module: &mut Module,
    evaluator: &CfgEvaluator,
    derive_enabled: bool,
) -> anyhow::Result<usize> {
    let count = module.items.len();
    select_members(&mut module.items, evaluator)
        .map_err(|span| anyhow::anyhow!("invalid @cfg at {span:?}"))?;
    let filtered = count - module.items.len();
    crate::derives::expand_source_derives(&mut module.items, derive_enabled)?;
    Ok(filtered)
}

pub(crate) fn prepare_source_roster(
    sources: &[(&str, &str, &Module)],
    target: &TargetConfig,
    derive_enabled: bool,
) -> anyhow::Result<List<(Text, Text, Module)>> {
    expand_roster_derives(select_source_roster(sources, target)?, derive_enabled)
}

pub(crate) fn prepare_owned_source_roster(
    sources: List<(Text, Text, Module)>,
    target: &TargetConfig,
    derive_enabled: bool,
) -> anyhow::Result<List<(Text, Text, Module)>> {
    let selected = select_roster(sources, target, std::convert::identity)?;
    expand_roster_derives(selected, derive_enabled)
}

fn expand_roster_derives(
    mut selected: List<(Text, Text, Module)>,
    derive_enabled: bool,
) -> anyhow::Result<List<(Text, Text, Module)>> {
    for (owner, _, module) in &mut selected {
        crate::derives::expand_source_derives(&mut module.items, derive_enabled)
            .map_err(|err| anyhow::anyhow!("{owner}: {err}"))?;
    }
    Ok(selected)
}

/// The caller provides a fresh checker with its language and backend policy.
/// Registry declarations retain their owner; only mounts populate local names.
/// Recovered/deferred errors are failures, just like direct `check_item` errors.
#[cfg(test)]
pub(crate) fn check_source_module(
    checker: &mut TypeChecker,
    owner: &str,
    module: &Module,
    registry: &SourceRegistry,
) -> Result<(), List<verum_diagnostics::Diagnostic>> {
    check_source_types(checker, owner, module, registry, verum_types::TypeError::to_diagnostic)
}

/// Keep original spans until the session responsible for parsing renders them.
pub(crate) fn check_source_types(
    checker: &mut TypeChecker,
    owner: &str,
    module: &Module,
    registry: &SourceRegistry,
    render: impl Fn(&verum_types::TypeError) -> verum_diagnostics::Diagnostic,
) -> Result<(), List<verum_diagnostics::Diagnostic>> {
    let render = |error: &verum_types::TypeError| error.source_diagnostic(module, &render);
    checker.set_current_module_path(owner);
    checker.set_module_registry(registry.clone());
    checker.register_stdlib_types_for_module(module);

    // Retain the file header: it also owns attributes such as the prelude
    // opt-out. It names this scope and is not itself a nested module to check.
    let mut body = std::borrow::Cow::Borrowed(module);
    // A minimal source graph may have no standard library. When it does,
    // use its actual prelude and the shared opt-out/idempotence policy.
    // Written mounts still undergo ordinary resolution, including failures.
    if !checker.prelude_seed_applied()
        && verum_ast::prelude::implicit_prelude_path(module)
            .is_some_and(|path| registry.read().get_by_path(path).is_some())
    {
        verum_ast::prelude::inject_implicit_prelude_mount(body.to_mut());
    }
    let mut errors = List::new();
    let declarations = checker.with_prepared_module(&body, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&body).iter().map(&render));
    });
    errors.extend(declarations.iter().map(&render));
    errors.extend(checker.take_deferred_errors().iter().map(&render));
    errors.extend(checker.diagnostic_sources().iter().map(render));
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

pub(crate) fn declared_owner(module: &Module, fallback: &str) -> Text {
    verum_vbc::codegen::VbcCodegen::resolve_full_module_path(module, fallback)
        .map(Into::into)
        .unwrap_or_else(|| fallback.into())
}

#[cfg(test)]
#[path = "../tests/unit/owned_source_semantics.rs"]
mod tests;
