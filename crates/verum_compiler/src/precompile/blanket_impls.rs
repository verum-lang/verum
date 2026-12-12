//! Recover implementation templates that have no concrete VBC type owner.
//! The code generator's base-to-derived index and the checker's full
//! declaration evidence represent different receiver shapes.
use std::path::Path;

use anyhow::{Context, Result};
use verum_ast::decl::{ImplDecl, ImplKind};
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_common::Text;
use verum_types::core_metadata::{CoreMetadata, ImplementationDescriptor};

use verum_ast::source_implementation::{blanket_receiver, borrowed_receiver};
use verum_ast::ty::{GenericParamKind, PathSegment, TypeBoundKind};
use verum_common::OrderedSet;

use crate::core_compiler::StdlibModuleResolver;

pub(super) fn scan_blanket_impls(
    metadata: &mut CoreMetadata,
    root: &Path,
    verbose: bool,
) -> Result<()> {
    let target = super::Session::new(super::CompilerOptions::default())
        .target_config()
        .clone();
    let mut resolver = StdlibModuleResolver::with_target(root, target.clone());
    resolver
        .discover()
        .map_err(|error| anyhow::anyhow!("select stdlib templates: {error}"))?;
    let cfg = verum_ast::cfg::CfgEvaluator::with_config(target);
    let mut found = OrderedSet::new();
    let mut parsed = 0usize;
    let before = metadata.implementations.len();

    for group in resolver.modules_in_order() {
        for path in &group.source_files {
            let content = std::fs::read_to_string(path)
                .with_context(|| format!("read implementation source {}", path.display()))?;
            if !content.contains("implement") {
                continue;
            }
            let module = verum_fast_parser::Parser::new(&content)
                .parse_module()
                .map_err(|error| {
                    anyhow::anyhow!("parse implementation source {}: {error:?}", path.display())
                })?;
            let relative = path
                .strip_prefix(root)?
                .to_string_lossy()
                .replace('\\', "/");
            let owner = Text::from(crate::stdlib_index::file_path_to_module_path(&relative));
            parsed += 1;
            for item in &module.items {
                let verum_ast::ItemKind::Impl(decl) = &item.kind else {
                    continue;
                };
                let ImplKind::Protocol { protocol, .. } = &decl.kind else {
                    continue;
                };
                let (active, failures) = cfg.should_include_with_failures(&item.attributes);
                anyhow::ensure!(
                    failures.is_empty(),
                    "invalid @cfg on implementation in {owner}"
                );
                if !active {
                    continue;
                }
                if let Some((_, _, target_type)) = borrowed_receiver(decl) {
                    retain_borrowed(metadata, &owner, &module, &cfg, decl, target_type)?;
                    continue;
                }

                // Only a direct bound on a bare receiver supplies the
                // base-to-derived implication used to materialize VBC.
                let Some((_, target)) = blanket_receiver(decl) else {
                    continue;
                };
                let Some(PathSegment::Name(derived)) = protocol.segments.last() else {
                    continue;
                };
                for parameter in &decl.generics {
                    let GenericParamKind::Type { name, bounds, .. } = &parameter.kind else {
                        continue;
                    };
                    if name.as_str() != target {
                        continue;
                    }
                    for bound in bounds {
                        let TypeBoundKind::Protocol(path) = &bound.kind else {
                            continue;
                        };
                        if let Some(PathSegment::Name(base)) = path.segments.last() {
                            found.insert((
                                base.name.clone(),
                                derived.name.clone(),
                                Text::from(relative.as_str()),
                            ));
                        }
                    }
                }
            }
        }
    }
    metadata.blanket_impls = found.into_iter().collect();
    if verbose || std::env::var("VERUM_TRACE_BLANKETS").is_ok() {
        eprintln!(
            "[precompile] blanket impls: {parsed} file(s) parsed, {} base-to-derived pair(s), {} borrowed template(s)",
            metadata.blanket_impls.len(),
            metadata.implementations.len() - before
        );
    }
    Ok(())
}

/// Resolve the exact owner of the written protocol in its declaring file.
/// A blocked binding must not fall through to the prelude or a bare-name entry.
fn protocol_key(
    metadata: &CoreMetadata,
    owner: &Text,
    module: &verum_ast::Module,
    declaration: &ImplDecl,
) -> anyhow::Result<Text> {
    let ImplKind::Protocol { protocol, .. } = &declaration.kind else {
        anyhow::bail!("expected a protocol implementation in {owner}");
    };
    let written = protocol.to_string().replace("::", ".");
    let (head, tail) = written.split_once('.').unwrap_or((&written, ""));
    let binding = metadata
        .declaration_type_bindings
        .get(owner)
        .and_then(|bindings| bindings.get(&Text::from(head)));
    let (prefix, name) = if let Some(binding) = binding {
        let path = binding
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("ambiguous protocol binding `{head}` in {owner}"))?;
        let path = if tail.is_empty() {
            path.clone()
        } else {
            format!("{path}.{tail}").into()
        };
        return canonical_protocol(metadata, path.as_str());
    } else if let Some((prefix, name)) = written.rsplit_once('.') {
        (prefix, name)
    } else {
        (owner.as_str(), written.as_str())
    };
    let key = Text::from(format!("{prefix}.{name}"));
    if metadata.types.contains_key(&key)
        || metadata.protocols.contains_key(&key)
        || !tail.is_empty()
    {
        return canonical_protocol(metadata, &key);
    }
    let prelude = verum_ast::prelude::implicit_prelude_path(module)
        .ok_or_else(|| anyhow::anyhow!("unknown protocol `{name}` in {owner}"))?;
    let mut resolved = None;
    for (alias, original, source) in metadata
        .module_reexports
        .get(&Text::from(prelude))
        .into_iter()
        .flatten()
    {
        if alias.as_str() != name {
            continue;
        }
        let candidate = canonical_protocol(metadata, &format!("{source}.{original}"))?;
        if let Some(previous) = &resolved {
            anyhow::ensure!(
                *previous == candidate,
                "ambiguous prelude protocol `{name}` in {owner}"
            );
        }
        resolved = Some(candidate);
    }
    resolved.ok_or_else(|| anyhow::anyhow!("no lexical protocol binding for `{name}` in {owner}"))
}

fn canonical_protocol(metadata: &CoreMetadata, key: &str) -> anyhow::Result<Text> {
    let key = Text::from(key);
    let descriptor = metadata
        .types
        .get(&key)
        .filter(|entry| {
            entry
                .source_declaration
                .as_ref()
                .is_some_and(|ty| matches!(ty.body, verum_ast::TypeDeclBody::Protocol(_)))
        })
        .ok_or_else(|| anyhow::anyhow!("missing protocol declaration `{key}`"))?;
    let origin = descriptor
        .origin_module_path
        .as_ref()
        .filter(|path| !path.is_empty())
        .unwrap_or(&descriptor.module_path);
    Ok(verum_common::qualified_name::qualify_module_name(
        origin,
        &descriptor.name,
    ))
}

fn retain_borrowed(
    metadata: &mut CoreMetadata,
    owner: &Text,
    module: &verum_ast::Module,
    cfg: &verum_ast::cfg::CfgEvaluator,
    decl: &ImplDecl,
    target_type: Text,
) -> anyhow::Result<()> {
    let protocol = protocol_key(metadata, owner, module, decl)?;
    let selected = cfg.selected_impl_items(decl).map_err(|span| {
        anyhow::anyhow!("invalid @cfg on implementation member in {owner} at {span:?}")
    })?;
    let source =
        AssociatedImplementationSource::new_with_items(owner.clone(), decl, selected.as_slice())
            .map_err(|error| anyhow::anyhow!("retaining implementation from {owner}: {error}"))?;
    let descriptor = ImplementationDescriptor {
        protocol,
        target_type,
        source_implementation: Some(source),
        generic_params: Default::default(),
        where_clause: Default::default(),
        associated_types: Default::default(),
        methods: Default::default(),
        protocol_args: Default::default(),
    };
    if !metadata.implementations.contains(&descriptor) {
        metadata.implementations.push(descriptor);
    }
    Ok(())
}
