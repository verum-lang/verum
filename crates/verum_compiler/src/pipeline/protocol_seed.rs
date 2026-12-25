//! Protocol bodies for default methods and blanket implementations must have
//! the same declaration and source coordinates as the session's normal imports.

use std::path::PathBuf;
use std::sync::{Arc, OnceLock};
use verum_ast::Module;

use super::{BuildMode, CompilationPipeline};

const PROTOCOLS: &str = "core.base.protocols";

enum ProtocolSource {
    Session,
    Embedded,
}

/// The companion contains executable defaults. Its parser-local file IDs and
/// bodies are not declaration identities. The type checker must see exactly
/// the same body-free headers here and when a client mounts these protocols.
fn archived_headers(
    companion: &Module,
    metadata: &verum_types::core_metadata_index::CoreMetadataIndex,
) -> anyhow::Result<Module> {
    use verum_ast::{ItemKind, TypeDeclBody};
    use verum_common::Text;

    let mut headers = Module::empty(verum_ast::FileId::dummy());
    for item in &companion.items {
        let ItemKind::Type(source) = &item.kind else {
            continue;
        };
        if !matches!(source.body, TypeDeclBody::Protocol(_)) {
            continue;
        }
        let key = Text::from(format!("{PROTOCOLS}.{}", source.name.name));
        let declaration = metadata
            .get_type(key.as_str())
            .filter(|ty| {
                let owner = ty
                    .origin_module_path
                    .as_ref()
                    .filter(|s| !s.is_empty())
                    .unwrap_or(&ty.module_path);
                owner.as_str() == PROTOCOLS && ty.name == source.name.name
            })
            .and_then(|ty| ty.source_declaration.as_ref())
            .filter(|decl| {
                decl.name.name == source.name.name && matches!(decl.body, TypeDeclBody::Protocol(_))
            })
            .ok_or_else(|| anyhow::anyhow!("missing owned protocol declaration for {key}"))?;
        headers.items.push(verum_ast::Item::new_with_attrs(
            ItemKind::Type(declaration.clone()),
            item.attributes.clone(),
            declaration.span,
        ));
    }
    Ok(headers)
}

/// A declaration with a concrete target belongs to that target. Open and
/// receiver-bounded impls in the archive belong to the protocol instead.
/// Only blanket templates absent from both catalogues need the companion
/// AST here. Executable defaults still come from the complete source module.
fn companion_templates(
    companion: &Module,
    metadata: &verum_types::core_metadata_index::CoreMetadataIndex,
) -> anyhow::Result<Module> {
    use verum_ast::{ItemKind, decl::ImplKind, source_implementation::blanket_receiver};
    use verum_common::{Map, Text};

    // Both inputs are from one verified SDK snapshot. File IDs are local to
    // the two parses, so identify a source range within its declaring module.
    let mut retained: Map<(u32, u32), (Text, Option<(usize, Text)>)> = Map::new();
    if let Some(blankets) = metadata.protocol_companion_blankets() {
        for (start, end, proto_name, slot) in blankets {
            let key = (*start, *end);
            let head = (proto_name.clone(), slot.clone());
            if let Some(previous) = retained.insert(key, head.clone()) {
                anyhow::ensure!(
                    previous == head,
                    "ambiguous protocol implementation in {PROTOCOLS}"
                );
            }
        }
    } else if let Some(in_mem) = metadata.as_in_memory() {
        for row in &in_mem.implementations {
            let Some(source) = &row.source_implementation else {
                continue;
            };
            if source.origin_module() != PROTOCOLS || source.blanket_receiver().is_none() {
                continue;
            }
            let declaration = source
                .declaration()
                .map_err(|error| anyhow::anyhow!("{error}"))?;
            let ImplKind::Protocol { protocol, .. } = &declaration.kind else {
                anyhow::bail!("expected an archived protocol implementation in {PROTOCOLS}");
            };
            let key = (declaration.span.start, declaration.span.end);
            let head = (
                Text::from(protocol.to_string()),
                source.blanket_receiver().map(|(i, n)| (i, Text::from(n))),
            );
            if let Some(previous) = retained.insert(key, head.clone()) {
                anyhow::ensure!(
                    previous == head,
                    "ambiguous protocol implementation in {PROTOCOLS}"
                );
            }
        }
    }

    let mut templates = Module::empty(companion.file_id);
    for item in &companion.items {
        let ItemKind::Impl(declaration) = &item.kind else {
            continue;
        };
        let ImplKind::Protocol { protocol, .. } = &declaration.kind else {
            continue;
        };
        let Some(receiver) = blanket_receiver(declaration) else {
            continue;
        };
        let key = (declaration.span.start, declaration.span.end);
        if let Some((name, slot)) = retained.get(&key) {
            let expected_slot = Some((receiver.0, Text::from(receiver.1)));
            anyhow::ensure!(
                name.as_str() == protocol.to_string() && *slot == expected_slot,
                "archived protocol head disagrees with {PROTOCOLS} at byte {}",
                key.0
            );
        } else {
            templates.items.push(item.clone());
        }
    }
    Ok(templates)
}

impl CompilationPipeline<'_> {
    pub(super) fn stdlib_source_root(&self) -> Option<PathBuf> {
        match &self.build_mode {
            BuildMode::StdlibBootstrap { config } => Some(config.stdlib_path.clone()),
            BuildMode::Normal => std::env::var_os("VERUM_STDLIB_PATH")
                .map(PathBuf::from)
                .filter(|path| path.exists()),
        }
    }

    pub(super) fn seed_typechecker_protocols(
        &self,
        checker: &mut verum_types::TypeChecker,
    ) -> anyhow::Result<()> {
        self.with_stdlib_protocols(|module, origin| {
            match origin {
                ProtocolSource::Session => {
                    checker.register_module_protocols(module, PROTOCOLS);
                    checker.register_module_blanket_impls(module, PROTOCOLS);
                }
                ProtocolSource::Embedded => {
                    let metadata = self
                        .stdlib_metadata
                        .get()
                        .ok_or_else(|| anyhow::anyhow!("missing embedded protocol metadata"))?;
                    let headers = archived_headers(module, metadata)?;
                    let templates = companion_templates(module, metadata)?;
                    checker.register_module_protocols(&headers, PROTOCOLS);
                    checker.register_module_blanket_impls(&templates, PROTOCOLS);
                }
            }
            Ok(())
        })?
        .unwrap_or(Ok(()))
    }

    pub(super) fn seed_codegen_sources(
        &self,
        codegen: &mut verum_vbc::codegen::VbcCodegen,
        entry: &Module,
        siblings: &[Arc<Module>],
    ) -> anyhow::Result<()> {
        use verum_vbc::codegen::{CodegenError, SourceMountSession};
        codegen.register_source_files(self.session.all_sources());
        let Some(root) = self.stdlib_source_root() else {
            self.with_stdlib_protocols(|module, _| codegen.collect_protocol_definitions(module))?;
            return Ok(());
        };
        let root = root
            .to_str()
            .ok_or_else(|| anyhow::anyhow!("invalid stdlib source path"))?;
        let protocols = self
            .with_stdlib_protocols(|module, _| module.clone())?
            .filter(|module| {
                entry.file_id != module.file_id
                    && siblings
                        .iter()
                        .all(|sibling| sibling.file_id != module.file_id)
            });
        let mut roots = Vec::new();
        for module in protocols
            .iter()
            .chain(std::iter::once(entry))
            .chain(siblings.iter().map(Arc::as_ref))
        {
            let source = self.session.get_source(module.file_id).ok_or_else(|| {
                anyhow::anyhow!(
                    "selected declaration has no session source: {:?}",
                    module.file_id
                )
            })?;
            let path = source
                .path
                .as_ref()
                .and_then(|path| path.to_str())
                .ok_or_else(|| {
                    anyhow::anyhow!(
                        "selected declaration requires a source path: {}",
                        source.name
                    )
                })?;
            let mut selected = module.clone();
            verum_ast::prelude::inject_implicit_prelude_mount(&mut selected);
            roots.push((selected, path.to_owned()));
        }
        let files: Vec<_> = roots
            .iter()
            .map(|(module, path)| (module, path.as_str()))
            .collect();
        let open = |path: &std::path::Path| {
            let id = self
                .session
                .load_file(path)
                .map_err(|error| CodegenError::internal(error.to_string()))?;
            self.session.get_source(id).ok_or_else(|| {
                CodegenError::internal(format!("missing selected source for {}", path.display()))
            })
        };
        codegen.resolve_unit_mounts(
            &files,
            root,
            Some(SourceMountSession {
                open: &open,
                allocate_id: &|| self.session.allocate_file_id(),
            }),
        )?;
        if protocols.is_some() {
            // Root bodies are owned by the caller. Only the ambient protocol
            // root is contributed by this phase, including its runtime slots.
            codegen.collect_unit_declarations(&[files[0].0])?;
        }
        Ok(())
    }

    fn with_stdlib_protocols<R>(
        &self,
        seed: impl FnOnce(&Module, ProtocolSource) -> R,
    ) -> anyhow::Result<Option<R>> {
        let registered = self.session.module_registry().read().get_by_path(PROTOCOLS);
        let from_source = self.stdlib_source_root().is_some();
        if let Some(module) = registered.as_ref()
            && (from_source || !module.source.is_empty())
        {
            Ok(Some(seed(&module.ast, ProtocolSource::Session)))
        } else if !from_source && self.stdlib_metadata.is_embedded() {
            // Only the embedded archive has this matching source companion.
            Ok(embedded_protocols()?.map(|module| seed(module, ProtocolSource::Embedded)))
        } else {
            Ok(None)
        }
    }
}

/// Call only after normal declaration selection. Other protocol owners
/// retain their exact path in the complete embedded archive.
pub(super) fn embedded_source_file(file: &str) -> anyhow::Result<Option<&'static str>> {
    #[cfg(feature = "embed-stdlib-source")]
    if file == "base/protocols.vr" {
        return crate::embedded_stdlib::protocol_source();
    }
    Ok(crate::embedded_stdlib::get_embedded_stdlib().and_then(|archive| archive.get_file(file)))
}

/// An archive projects an empty module for mount resolution. Its companion
/// source supplies protocol defaults which require actual method bodies.
pub(crate) fn embedded_protocols() -> anyhow::Result<Option<&'static Module>> {
    static MODULE: OnceLock<Result<Module, verum_common::Text>> = OnceLock::new();
    let Some(source) = embedded_source_file("base/protocols.vr")? else {
        return Ok(None);
    };
    match MODULE.get_or_init(|| {
        verum_fast_parser::Parser::new(source)
            .parse_module()
            .map_err(|error| format!("cannot parse embedded core.base.protocols: {error:?}").into())
    }) {
        Ok(module) => Ok(Some(module)),
        Err(error) => anyhow::bail!("{error}"),
    }
}

#[cfg(test)]
#[path = "../../tests/unit/protocol_companion_templates.rs"]
mod template_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CompilerOptions, Session, pipeline::CoreConfig};
    use std::fs;
    use verum_ast::{ItemKind, TypeDeclBody, decl::ProtocolItemKind};
    use verum_types::core_metadata_index::CoreMetadataIndex;
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

    #[test]
    fn a_source_protocol_seed_uses_the_selected_declaration_and_session_file() {
        let first = tempfile::tempdir().unwrap();
        let second = tempfile::tempdir().unwrap();
        for (index, (root, method)) in [
            (first.path(), "first_default"),
            (second.path(), "second_default"),
        ]
        .into_iter()
        .enumerate()
        {
            let core = root.join("core");
            let file = core.join("base/protocols.vr");
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            let source = format!(
                "module core.base.protocols;\nmount core.base.value.Selected;\npublic type Default is protocol {{ fn {method}(&self, value: Selected) -> Selected {{ value }} }};\n"
            );
            fs::write(&file, &source).unwrap();
            fs::write(
                core.join("base/value.vr"),
                "module core.base.value;\npublic type Selected is { public value: Int };\n",
            )
            .unwrap();
            let mut session = Session::new(CompilerOptions::default());
            for padding in 0..index + 1 {
                session
                    .load_source_string("", root.join(format!("input_{padding}.vr")))
                    .unwrap();
            }
            let mut pipeline = CompilationPipeline::new_core(&mut session, CoreConfig::new(core));
            pipeline.load_stdlib_modules_scoped(None).unwrap();
            let mut checker = verum_types::TypeChecker::with_minimal_context();
            checker.set_module_registry(pipeline.session.module_registry());
            checker.set_lazy_resolver(pipeline.lazy_resolver.clone());
            pipeline.seed_typechecker_protocols(&mut checker).unwrap();
            assert!(
                checker.diagnostics().is_empty(),
                "{:?}",
                checker.diagnostics()
            );
            let mut codegen = VbcCodegen::with_config(CodegenConfig::new("probe"));
            pipeline
                .with_stdlib_protocols(|protocols, _| {
                    codegen.collect_protocol_definitions(protocols)
                })
                .unwrap();
            assert!(
                codegen.export_protocols()["Default"]
                    .default_methods
                    .contains_key(method)
            );
            let mut seen = false;
            pipeline
                .with_stdlib_protocols(|module, _| {
                    let selected = pipeline.session.get_source(module.file_id).unwrap();
                    assert_eq!(selected.path.as_ref(), Some(&file));
                    assert_eq!(selected.source.as_str(), source);
                    let declaration = module
                        .items
                        .iter()
                        .find_map(|item| match &item.kind {
                            ItemKind::Type(ty) if ty.name.name.as_str() == "Default" => Some(ty),
                            _ => None,
                        })
                        .unwrap();
                    assert_eq!(declaration.span.file_id, module.file_id);
                    let TypeDeclBody::Protocol(body) = &declaration.body else {
                        panic!("expected protocol")
                    };
                    let ProtocolItemKind::Function { decl, .. } = &body.items[0].kind else {
                        panic!("expected method")
                    };
                    assert_eq!(decl.name.name.as_str(), method);
                    seen = true;
                })
                .unwrap();
            assert!(seen, "the selected protocol must be available for seeding");
        }
    }

    #[test]
    fn archive_companion_protocols_supply_their_default_method_bodies() {
        if crate::embedded_stdlib::get_embedded_stdlib().is_none() {
            assert!(embedded_protocols().unwrap().is_none());
            return;
        }
        let module = embedded_protocols()
            .unwrap()
            .expect("embedded protocol source");
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("probe"));
        codegen.collect_protocol_definitions(module);
        let declared = codegen.export_protocols();
        assert!(declared["PartialEq"].default_methods.contains_key("ne"));
        assert!(declared["Hash"].default_methods.contains_key("hash_value"));
        // The bootstrap compiler embeds the source SDK before the first
        // runtime archive exists. That source alone cannot authorize headers.
        let empty_index = CoreMetadataIndex::from_metadata(Arc::new(Default::default()));
        assert!(archived_headers(module, &empty_index).is_err());
        assert_eq!(
            crate::embedded_stdlib_metadata::has_runtime_metadata(),
            crate::embedded_stdlib_vbc::has_runtime_archive()
        );
        if !crate::embedded_stdlib_vbc::has_runtime_archive() {
            return;
        }
        let metadata = crate::embedded_stdlib_metadata::get_runtime_metadata_index()
            .expect("an embedded archive requires its matching declaration metadata");
        let headers = archived_headers(module, &metadata).unwrap();
        let mut projected = verum_types::core_metadata::CoreMetadata::default();
        for item in &headers.items {
            let ItemKind::Type(ty) = &item.kind else {
                panic!("expected protocol")
            };
            let key = verum_common::Text::from(format!("{PROTOCOLS}.{}", ty.name.name));
            let descriptor = metadata.get_type(key.as_str()).unwrap();
            assert_eq!(descriptor.source_declaration.as_ref(), Some(ty));
            verum_ast::source_signature::validate_source_type_declaration(ty).unwrap();
            projected.types.insert(key, descriptor.clone());
        }
        let key = verum_common::Text::from("core.base.protocols.PartialEq");
        projected.types.get_mut(&key).unwrap().origin_module_path = Some("foreign".into());
        let foreign = CoreMetadataIndex::from_metadata(projected.clone().into());
        assert!(archived_headers(module, &foreign).is_err());
        projected.types.remove(&key);
        let missing = CoreMetadataIndex::from_metadata(projected.into());
        assert!(archived_headers(module, &missing).is_err());
    }
}
