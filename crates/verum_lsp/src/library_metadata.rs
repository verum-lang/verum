//! Immutable release metadata shared by every language-service transport.
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{io::Read, path::Path, sync::Arc};
use verum_common::Text;
use verum_types::core_metadata::CoreMetadata;

const ARTIFACT_LIMIT: u64 = 512 * 1024 * 1024;

#[derive(Clone, Debug, Serialize)]
pub struct LibraryIdentity {
    pub sha256: Text,
    pub format_version: u32,
}

pub struct LibraryMetadata {
    pub(crate) snapshot: Arc<verum_types::CoreMetadataSnapshot>,
    pub(crate) registry: verum_modules::ModuleRegistry,
    pub identity: LibraryIdentity,
    pub(crate) sources: Option<crate::library_source::LibrarySources>,
}

impl LibraryMetadata {
    /// Build a single language-service view of a matched SDK. The callback
    /// must read the exact immutable source archive supplied here. A bootstrap
    /// compiler with no metadata provides no library, as in the CLI.
    pub fn from_release(
        metadata: &'static [u8],
        archive: verum_types::core_metadata::ProjectionArchive,
        sources: &'static [u8],
        read: fn(&str) -> Option<&'static str>,
    ) -> Result<Option<Arc<Self>>> {
        if metadata.is_empty() {
            return Ok(None);
        }
        let mut library = Self::decode_static_with_archive(metadata, Some(archive))?;
        if !sources.is_empty() {
            library = library.with_sources(crate::library_source::LibrarySources::new(sources, read))?;
        }
        Ok(Some(library))
    }

    /// Decode the same sidecar embedded in release compilers. Invalid or
    /// incompatible artifacts are errors, never a source-fallback trigger.
    pub fn decode(bytes: &[u8]) -> Result<Arc<Self>> {
        Self::decode_with_archive(bytes, None)
    }

    /// Zero-copy static decode path used by embedded release compilers (`VRMETA2\0`
    /// opens only the compact directory in <2 ms and decodes 0 module AST shards).
    pub fn decode_static_with_archive(
        bytes: &'static [u8],
        archive: Option<verum_types::core_metadata::ProjectionArchive>,
    ) -> Result<Arc<Self>> {
        ensure!(!bytes.is_empty(), "Library metadata is empty");
        ensure!(
            bytes.len() as u64 <= ARTIFACT_LIMIT,
            "Library metadata exceeds size limit"
        );
        let index = verum_types::core_metadata_index::CoreMetadataIndex::open_static(bytes)
            .map_err(|error| anyhow::anyhow!("Invalid or incompatible library metadata: {error}"))?;
        Self::from_index(Arc::new(index), bytes, archive)
    }

    /// The embedded compiler supplies its immutable VBC archive. A standalone
    /// declaration sidecar does not establish executable receiver evidence.
    pub fn decode_with_archive(
        bytes: &[u8],
        archive: Option<verum_types::core_metadata::ProjectionArchive>,
    ) -> Result<Arc<Self>> {
        ensure!(!bytes.is_empty(), "Library metadata is empty");
        ensure!(
            bytes.len() as u64 <= ARTIFACT_LIMIT,
            "Library metadata exceeds size limit"
        );
        let owned: Arc<[u8]> = Arc::from(bytes);
        let index = verum_types::core_metadata_index::CoreMetadataIndex::open_owned(owned)
            .map_err(|error| anyhow::anyhow!("Invalid or incompatible library metadata: {error}"))?;
        Self::from_index(Arc::new(index), bytes, archive)
    }

    fn from_index(
        index: Arc<verum_types::core_metadata_index::CoreMetadataIndex>,
        bytes: &[u8],
        archive: Option<verum_types::core_metadata::ProjectionArchive>,
    ) -> Result<Arc<Self>> {
        if let Some(loader) = archive {
            index.bind_runtime_archive(loader);
        }
        let mut registry = verum_modules::ModuleRegistry::new();
        for module in verum_types::module_projection::project_modules_from_index(&index, None, |_| {
            registry.allocate_id()
        })? {
            if let Some(cog) = module.path.segments().first() {
                registry.register_external_cog(cog.clone());
            }
            registry.register(module);
        }
        let format_version = index.version();
        let snapshot = Arc::new(verum_types::CoreMetadataSnapshot::prepare_from_index(
            index,
            &verum_types::AnalysisControl::default(),
        )?);
        Ok(Arc::new(Self {
            registry,
            sources: None,
            identity: LibraryIdentity {
                sha256: hex::encode(Sha256::digest(bytes)).into(),
                format_version,
            },
            snapshot,
        }))
    }

    /// Attach an immutable source reader before sharing this metadata.
    /// A standalone sidecar has no implicit authority over disk files.
    pub fn with_sources(mut self: Arc<Self>, sources: crate::library_source::LibrarySources) -> Result<Arc<Self>> {
        let metadata = Arc::get_mut(&mut self).context("SDK metadata already shared")?;
        ensure!(metadata.sources.is_none(), "SDK sources already bound");
        metadata.sources = Some(sources);
        Ok(self)
    }

    pub fn load(path: &Path) -> Result<Arc<Self>> {
        let file = std::fs::File::open(path).context("Open library metadata")?;
        let mut bytes = Vec::new();
        file.take(ARTIFACT_LIMIT + 1).read_to_end(&mut bytes)?;
        Self::decode(&bytes)
    }

    #[inline]
    pub fn index(&self) -> &Arc<verum_types::core_metadata_index::CoreMetadataIndex> {
        self.snapshot.index()
    }

    pub fn metadata(&self) -> &CoreMetadata {
        self.snapshot.metadata()
    }
}
