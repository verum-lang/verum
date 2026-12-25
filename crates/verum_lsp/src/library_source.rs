//! An immutable source view tied to the installed compiler. The directory in
//! the metadata owns export resolution. No filesystem or workspace fallback.
use crate::{DocumentState, library_metadata::LibraryMetadata, project_context::MountResolution};
use sha2::{Digest, Sha256};
use std::sync::{Arc, OnceLock};
use tower_lsp::lsp_types::{Location, Position, Url};
use verum_ast::mount_paths::{MountPathKind, mount_paths};
use verum_ast::{ItemKind, Visibility};
use verum_common::{List, Map, Text};
use verum_modules::documentation::Documentation;
use verum_modules::{ExportKind, ImportResolver, ModuleId};

pub(crate) const SCHEME: &str = "verum-stdlib";

/// One parsed source per revision, shared by member lookup and hover.
/// Documentation remains lazy for callers that only request a location.
#[derive(Debug)]
pub(crate) struct SourceIndex {
    pub(crate) module: verum_ast::Module,
    docs: OnceLock<Documentation>,
}

impl SourceIndex {
    pub(crate) fn parse(text: &str) -> Option<Arc<Self>> {
        let module = crate::source_parsing::parse(text, verum_ast::FileId::new(0)).ok()?;
        Some(Arc::new(Self {
            module,
            docs: OnceLock::new(),
        }))
    }

    pub(crate) fn documentation(&self, text: &str) -> &Documentation {
        self.docs
            .get_or_init(|| verum_modules::documentation::collect(&self.module, text))
    }
}

pub struct LibrarySources {
    prefix: Text,
    read: fn(&str) -> Option<&'static str>,
    // Least recently used first. The small fixed bound avoids retaining
    // the entire parsed standard library during long editor sessions.
    indexes: parking_lot::Mutex<List<(Text, Arc<SourceIndex>)>>,
    locations: parking_lot::Mutex<Map<(Text, Text), Option<Location>>>,
}

impl LibrarySources {
    /// The reader must only consult this exact immutable compiler archive.
    pub fn new(archive: &'static [u8], read: fn(&str) -> Option<&'static str>) -> Self {
        let digest = hex::encode(Sha256::digest(archive));
        Self {
            prefix: format!("{SCHEME}://{digest}/core/").into(),
            read,
            locations: Default::default(),
            indexes: Default::default(),
        }
    }

    fn path<'a>(&self, raw: &'a str) -> Option<&'a str> {
        let path = raw.strip_prefix(self.prefix.as_str())?;
        let stem = path.strip_suffix(".vr")?;
        // Match the raw wire spelling. Parsing with Url first would erase
        // traversal segments. SDK file names are module identifiers.
        stem.split('/')
            .all(|part| {
                !part.is_empty()
                    && part
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            })
            .then_some(path)
    }

    pub fn text(&self, raw: &str) -> Option<&'static str> {
        (self.read)(self.path(raw)?)
    }

    pub(crate) fn index(&self, raw: &str) -> Option<Arc<SourceIndex>> {
        {
            let mut cache = self.indexes.lock();
            if let Some(i) = cache.iter().position(|(uri, _)| uri.as_str() == raw) {
                let hit = cache.remove(i);
                let result = hit.1.clone();
                cache.push(hit);
                return Some(result);
            }
        }
        let index = SourceIndex::parse(self.text(raw)?)?;
        let mut cache = self.indexes.lock();
        if let Some((_, hit)) = cache.iter().find(|(uri, _)| uri.as_str() == raw) {
            return Some(hit.clone());
        }
        if cache.len() >= 16 {
            cache.remove(0);
        }
        cache.push((Text::from(raw), index.clone()));
        Some(index)
    }

    fn find(&self, module: &str, name: &str) -> Option<Location> {
        let stem = module.strip_prefix("core.")?.replace('.', "/");
        for path in [format!("{stem}.vr"), format!("{stem}/mod.vr")] {
            let uri = format!("{}{path}", self.prefix);
            if let Some(text) = self.text(&uri)
                && let Some(index) = self.index(&uri)
                && let Some(range) =
                    crate::goto_definition::declaration_in_source(&index.module, text, name)
            {
                return Some(Location::new(Url::parse(&uri).ok()?, range));
            }
        }
        None
    }

    fn location(&self, module: &str, name: &str) -> Option<Location> {
        let key = (Text::from(module), Text::from(name));
        if let Some(hit) = self.locations.lock().get(&key) {
            return hit.clone();
        }
        let result = self.find(module, name);
        // Entries are only inserted for verified public exports.
        self.locations.lock().insert(key, result.clone());
        result
    }
}

fn unique(values: impl IntoIterator<Item = Location>) -> Option<Location> {
    let mut values = values.into_iter();
    let first = values.next()?;
    values.all(|other| other == first).then_some(first)
}

fn names_type(kind: ExportKind) -> bool {
    matches!(kind, ExportKind::Type | ExportKind::Protocol)
}

/// A broken named import still indicates the intended declaration. Don't
/// send the user to a same-spelled implicit export while they repair it.
fn claims_name(mount: &verum_ast::MountDecl, name: &str) -> bool {
    mount_paths(&mount.tree)
        .filter_leaves(|path, kind, alias| {
            kind == MountPathKind::Named
                && alias.map_or_else(|| path.last_segment_name(), |id| id.as_str()) == name
        })
        .next()
        .is_some()
}

impl LibraryMetadata {
    pub(crate) fn export_location(
        &self,
        module: &str,
        symbol: &Text,
        types_only: bool,
    ) -> Option<Location> {
        let info = self.registry.get_by_path(module)?;
        let export = info.exports.get(symbol)?;
        if export.visibility != Visibility::Public || (types_only && !names_type(export.kind)) {
            return None;
        }
        let owner = self.registry.get(export.source_module)?;
        let original = export.original_name.as_ref().unwrap_or(&export.name);
        self.sources
            .as_ref()?
            .location(&owner.path.to_string(), original)
    }

    /// Resolve against the same import machinery for a standalone source
    /// (including the SDK itself) that has no workspace analysis generation.
    fn mounted(
        &self,
        doc: &DocumentState,
        uri: &Url,
        name: &str,
        selected: Option<&verum_ast::Item>,
        types_only: bool,
    ) -> Option<Location> {
        let module = self
            .sources
            .as_ref()?
            .path(uri.as_str())
            .and_then(|p| p.strip_suffix(".vr"))
            .map(|p| {
                format!(
                    "core.{}",
                    p.strip_suffix("/mod").unwrap_or(p).replace('/', ".")
                )
            })
            .and_then(|p| self.registry.get_by_path(&p))
            .map(|m| m.id)
            .unwrap_or(ModuleId::new(u32::MAX));
        let mut resolver = ImportResolver::new();
        let mut hits = List::new();
        let standalone_cfg = OnceLock::new();
        let items = match selected {
            Some(item) => std::slice::from_ref(item),
            None => doc.module.as_ref()?.items.as_slice(),
        };
        for item in items {
            let ItemKind::Mount(mount) = &item.kind else {
                continue;
            };
            if let Some(resolution) = doc.mount_resolutions.get(&item.span.start) {
                if matches!(resolution, MountResolution::Unresolved { .. })
                    && claims_name(mount, name)
                {
                    return None;
                }
                continue;
            }
            // Project analysis records both resolved and failed written mounts.
            // An absent entry in that generation can be a cfg exclusion. Never
            // resurrect it by resolving the unfiltered editor AST against the SDK.
            // Standalone buffers have no such projection and use the host cfg.
            if doc.analysis_revision.is_some()
                || (!item.attributes.is_empty()
                    && !standalone_cfg
                        .get_or_init(verum_ast::cfg::CfgEvaluator::new)
                        .should_include_item(item))
            {
                continue;
            }
            let Ok(import) = resolver.resolve_import_in_registry(mount, module, &self.registry)
            else {
                if claims_name(mount, name) {
                    return None;
                }
                continue;
            };
            for binding in import.items {
                if binding.name == name || (selected.is_some() && binding.original_name == name) {
                    let owner = self.registry.get(binding.source_module)?;
                    hits.push(self.export_location(
                        &owner.path.to_string(),
                        &binding.original_name,
                        types_only,
                    )?);
                }
            }
        }
        if selected.is_none() && hits.is_empty() {
            let prelude = verum_ast::prelude::implicit_prelude_path(doc.module.as_ref()?)?;
            return self.export_location(prelude, &Text::from(name), types_only);
        }
        unique(hits)
    }
}

pub(crate) fn external(
    library: Option<&LibraryMetadata>,
    doc: &DocumentState,
    uri: &Url,
    position: Option<Position>,
    name: &str,
    types_only: bool,
) -> Option<Location> {
    if let Some((prefix, name)) = name.rsplit_once('.') {
        // A mounted function may return a record the caller never mounted by
        // name. Follow the qualified receiver in the same analysis generation.
        if types_only {
            let mut owners = doc
                .diagnostic_sources
                .values()
                .filter(|source| source.module_path.as_str() == prefix);
            if let Some(source) = owners.next() {
                if owners.next().is_some() {
                    return None;
                }
                let range = crate::goto_definition::declaration_in_source(
                    &source.index()?.module,
                    &source.text,
                    name,
                )?;
                return Some(Location::new(source.uri.clone(), range));
            }
        }
        return library?.export_location(prefix, &Text::from(name), types_only);
    }
    let offset = position.and_then(|p| crate::position_utils::lsp_position_to_offset(p, &doc.text));
    let selected = offset.and_then(|p| {
        doc.module.as_ref()?.items.iter().find(|item| {
            matches!(item.kind, ItemKind::Mount(_))
                && (item.span.start as usize..item.span.end as usize).contains(&p)
        })
    });
    let bindings = if let Some(item) = selected {
        // An inactive import must not inherit a same-spelled binding from
        // another import just because the cursor is on its declared name.
        let Some(resolution) = doc.mount_resolutions.get(&item.span.start) else {
            return library?.mounted(doc, uri, name, selected, types_only);
        };
        let MountResolution::Resolved { bindings } = resolution else {
            return None;
        };
        Some(doc.project_bindings.as_slice().get(bindings.clone())?)
    } else {
        None
    };
    let mut hits = List::new();
    for binding in bindings.unwrap_or(doc.project_bindings.as_slice()) {
        if binding.name == name || (bindings.is_some() && binding.original_name == name) {
            if types_only && !names_type(binding.kind) {
                return None;
            }
            let location = binding.definition.clone().or_else(|| {
                let (module, original) = binding.sdk_export.as_ref()?;
                library?.export_location(module, original, types_only)
            })?;
            hits.push(location);
        }
    }
    if !hits.is_empty() {
        return unique(hits);
    }
    if bindings.is_some() {
        return None;
    }
    library?.mounted(doc, uri, name, None, types_only)
}
