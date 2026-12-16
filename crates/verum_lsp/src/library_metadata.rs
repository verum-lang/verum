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
}

impl LibraryMetadata {
    /// Decode the same sidecar embedded in release compilers. Invalid or
    /// incompatible artifacts are errors, never a source-fallback trigger.
    pub fn decode(bytes: &[u8]) -> Result<Arc<Self>> {
        Self::decode_with_archive(bytes, None)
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
        let mut core = verum_types::core_metadata::decode_metadata(bytes)
            .map_err(|error| anyhow::anyhow!("Invalid or incompatible library metadata: {error}"))?;
        if let Some(loader) = archive {
            core.bind_receiver_projections(loader);
        }
        let mut registry = verum_modules::ModuleRegistry::new();
        for module in verum_types::module_projection::project_modules(&core, None, |_| {
            registry.allocate_id()
        })? {
            if let Some(cog) = module.path.segments().first() {
                registry.register_external_cog(cog.clone());
            }
            registry.register(module);
        }
        let core = Arc::new(core);
        let snapshot = Arc::new(verum_types::CoreMetadataSnapshot::prepare(
            core.clone(), &verum_types::AnalysisControl::default(),
        )?);
        Ok(Arc::new(Self {
            registry,
            identity: LibraryIdentity {
                sha256: hex::encode(Sha256::digest(bytes)).into(),
                format_version: core.version,
            },
            snapshot,
        }))
    }

    pub fn load(path: &Path) -> Result<Arc<Self>> {
        let file = std::fs::File::open(path).context("Open library metadata")?;
        let mut bytes = Vec::new();
        file.take(ARTIFACT_LIMIT + 1).read_to_end(&mut bytes)?;
        Self::decode(&bytes)
    }

    pub fn metadata(&self) -> &CoreMetadata {
        self.snapshot.metadata()
    }
}
