//! An immutable source view tied to the installed compiler. The directory in
//! the metadata owns export resolution. No filesystem or workspace fallback.
use crate::{DocumentState, library_metadata::LibraryMetadata, project_context::MountResolution};
use sha2::{Digest, Sha256};
use std::sync::{Arc, OnceLock};
use tower_lsp::lsp_types::{Location, Position, Url};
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

impl LibraryMetadata {
    pub(crate) fn export_location(
        &self,
        module: &str,
        symbol: &Text,
        types_only: bool,
    ) -> Option<Location> {
        let info = self.registry.get_by_path(module)?;
        let export = info.exports.get(symbol)?;
        if export.visibility != Visibility::Public
            || (types_only && !matches!(export.kind, ExportKind::Type | ExportKind::Protocol))
        {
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
        at: Option<usize>,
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
        let items = &doc.module.as_ref()?.items;
        let selected = at.and_then(|p| {
            items.iter().find(|item| {
                matches!(item.kind, ItemKind::Mount(_))
                    && (item.span.start as usize..item.span.end as usize).contains(&p)
            })
        });
        for item in items {
            if selected.is_some_and(|target| target.span != item.span) {
                continue;
            }
            let ItemKind::Mount(mount) = &item.kind else {
                continue;
            };
            if doc.mount_resolutions.contains_key(&item.span.start) {
                continue;
            }
            let on_mount =
                at.is_some_and(|p| (item.span.start as usize..item.span.end as usize).contains(&p));
            let Ok(import) = resolver.resolve_import_in_registry(mount, module, &self.registry)
            else {
                continue;
            };
            for binding in import.items {
                if binding.name == name || (on_mount && binding.original_name == name) {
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
        return library?.export_location(prefix, &Text::from(name), types_only);
    }
    let offset = position.and_then(|p| crate::position_utils::lsp_position_to_offset(p, &doc.text));
    let bindings = if let Some(resolution) = doc
        .module
        .iter()
        .flat_map(|m| m.items.iter())
        .find_map(|item| {
            let p = offset?;
            (item.span.start as usize <= p && p < item.span.end as usize)
                .then(|| doc.mount_resolutions.get(&item.span.start))
                .flatten()
        }) {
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
    library?.mounted(doc, uri, name, offset, types_only)
}
