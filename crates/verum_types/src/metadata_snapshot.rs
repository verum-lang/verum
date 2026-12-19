//! Immutable declaration indexes tied to one exact metadata allocation.
//! Mutable checker registrations and cancellation state are never shared here.
use crate::{
    AnalysisControl, Result, TypeChecker,
    core_metadata::CoreMetadata,
    core_metadata_index::CoreMetadataIndex,
};
use std::sync::Arc;
use verum_common::{List, Map, Set, Text};

pub(crate) type ImplementationIndex = Map<Text, List<usize>>;

pub(crate) type NominalIdentities = Map<Text, Text>;

pub struct CoreMetadataSnapshot {
    index: Arc<CoreMetadataIndex>,
    pub(crate) source_owners: Arc<crate::core_metadata::NominalSourceOwners>,
    pub(crate) identities: Arc<NominalIdentities>,
    pub(crate) implementations: Option<Arc<ImplementationIndex>>,
    pub(crate) names: Arc<MetadataNameIndex>,
}

impl CoreMetadataSnapshot {
    /// Prepare transactionally. A cancelled build publishes no partial index;
    /// the preparation control is not retained by the completed snapshot.
    pub fn prepare(metadata: Arc<CoreMetadata>, control: &AnalysisControl) -> Result<Self> {
        control.check()?;
        crate::core_metadata::validate_archive_array_extents(&metadata)
            .map_err(crate::TypeError::Other)?;
        let mut source_owners = crate::core_metadata::NominalSourceOwners::default();
        source_owners.admit(&metadata).map_err(|message| crate::TypeError::UniverseBinding {
            message, span: Default::default(),
        })?;
        let identities = Arc::new(nominal_identities(&metadata));
        let implementations = implementation_index(&metadata, Some(control), &mut 0)?;
        let names = MetadataNameIndex::prepare(&metadata, Some(control))?;
        Ok(Self {
            index: Arc::new(CoreMetadataIndex::from_metadata(metadata)),
            source_owners: Arc::new(source_owners),
            identities,
            implementations: Some(Arc::new(implementations)),
            names: Arc::new(names),
        })
    }

    /// Prepare a snapshot directly from a sharded [`CoreMetadataIndex`] without
    /// decoding any module AST shards (M4A / T5584).
    pub fn prepare_from_index(
        index: Arc<CoreMetadataIndex>,
        control: &AnalysisControl,
    ) -> Result<Self> {
        if let Some(in_mem) = index.as_in_memory() {
            return Self::prepare(Arc::clone(in_mem), control);
        }
        control.check()?;
        let dir = index
            .directory()
            .expect("sharded CoreMetadataIndex has directory");
        let mut source_owners = crate::core_metadata::NominalSourceOwners::default();
        source_owners
            .admit_digests(&dir.nominal_source_owner_digests)
            .map_err(|message| crate::TypeError::UniverseBinding {
                message,
                span: Default::default(),
            })?;
        let mut identities = NominalIdentities::with_capacity(dir.type_directory.len());
        for entry in &dir.type_directory {
            if !entry.is_alias {
                identities.insert(entry.key.clone(), entry.declaring_key.clone());
            }
        }
        let names = MetadataNameIndex::from_index(Arc::clone(&index), Some(control))?;
        Ok(Self {
            index,
            source_owners: Arc::new(source_owners),
            identities: Arc::new(identities),
            implementations: None,
            names: Arc::new(names),
        })
    }

    #[inline]
    pub fn index(&self) -> &Arc<CoreMetadataIndex> {
        &self.index
    }

    pub fn metadata(&self) -> &Arc<CoreMetadata> {
        self.index
            .materialize_full_ref()
            .expect("validated CoreMetadataSnapshot must materialize cleanly")
    }
}

pub(crate) fn nominal_identities(metadata: &CoreMetadata) -> NominalIdentities {
    metadata.types.iter()
        .filter(|(_, descriptor)| !matches!(descriptor.kind, crate::core_metadata::TypeDescriptorKind::Alias { .. }))
        .map(|(key, descriptor)| (key.clone(), crate::core_metadata::nominal_declaring_key(descriptor)))
        .collect()
}

/// An accelerator over raw declaration keys, not a declaration authority.
/// Buckets retain every alias and private entry in metadata key order. The
/// owner keeps these indexes paired with immutable metadata, outside its wire
/// representation; equal table lengths do not establish snapshot identity.
pub(crate) struct MetadataNameIndex {
    functions: Map<Text, List<Text>>,
    types: Map<Text, List<Text>>,
}

impl MetadataNameIndex {
    pub(crate) fn from_index(
        index: Arc<CoreMetadataIndex>,
        control: Option<&AnalysisControl>,
    ) -> Result<Self> {
        if let Some(in_mem) = index.as_in_memory() {
            return Self::prepare(in_mem, control);
        }
        if let Some(control) = control {
            control.check()?;
        }
        let dir = index.directory().expect("sharded index has directory");
        let mut functions: Map<Text, List<Text>> = Map::with_capacity(dir.free_fn_by_leaf.len());
        for (leaf, keys) in &dir.free_fn_by_leaf {
            functions.insert(leaf.clone(), keys.clone());
        }
        let mut types: Map<Text, List<Text>> = Map::new();
        for entry in &dir.type_directory {
            if let Some((_, leaf)) = entry.key.as_str().rsplit_once('.') {
                types
                    .entry(Text::from(leaf))
                    .or_default()
                    .push(entry.key.clone());
            }
        }
        Ok(Self { functions, types })
    }
    pub(crate) fn prepare(
        metadata: &CoreMetadata,
        control: Option<&AnalysisControl>,
    ) -> Result<Self> {
        fn buckets<'a>(
            keys: impl Iterator<Item = &'a Text>,
            control: Option<&AnalysisControl>,
        ) -> Result<Map<Text, List<Text>>> {
            if let Some(control) = control {
                control.check()?;
            }
            let mut index: Map<Text, List<Text>> = Map::new();
            for key in keys {
                if let Some(control) = control {
                    control.check()?;
                }
                if let Some((_, leaf)) = key.as_str().rsplit_once('.') {
                    index.entry(leaf.into()).or_default().push(key.clone());
                }
            }
            Ok(index)
        }
        Ok(Self {
            functions: buckets(metadata.functions.keys(), control)?,
            types: buckets(metadata.types.keys(), control)?,
        })
    }

    fn matching_suffix<'a>(
        index: &'a Map<Text, List<Text>>,
        item: &str,
    ) -> impl Iterator<Item = &'a Text> {
        let leaf = item.rsplit('.').next().unwrap_or(item);
        let suffix = format!(".{item}");
        index
            .get(&Text::from(leaf))
            .into_iter()
            .flat_map(|keys| keys.iter())
            .filter(move |key| key.as_str().ends_with(&suffix))
    }

    pub(crate) fn function_keys_between<'a>(
        &'a self,
        prefix: &str,
        item: &str,
    ) -> impl Iterator<Item = &'a Text> {
        let head = format!("{prefix}.");
        Self::matching_suffix(&self.functions, item)
            .filter(move |key| key.as_str().starts_with(&head))
    }

    pub(crate) fn function_keys_ending_with<'a>(
        &'a self,
        item: &str,
    ) -> impl Iterator<Item = &'a Text> {
        Self::matching_suffix(&self.functions, item)
    }

    pub(crate) fn type_keys_ending_with<'a>(
        &'a self,
        item: &str,
    ) -> impl Iterator<Item = &'a Text> {
        Self::matching_suffix(&self.types, item)
    }
}

pub(crate) fn implementation_index(
    metadata: &CoreMetadata,
    control: Option<&AnalysisControl>,
    scanned: &mut usize,
) -> Result<ImplementationIndex> {
    if let Some(control) = control {
        control.check()?;
    }
    let mut index: ImplementationIndex = Map::new();
    let mut declarations = Set::new();
    for (position, implementation) in metadata.implementations.iter().enumerate() {
        if let Some(control) = control {
            control.check()?;
        }
        *scanned += 1;
        if !declarations.insert(implementation) {
            continue;
        }
        let owner = metadata
            .types
            .get(implementation.attachment_owner())
            .map(TypeChecker::metadata_declaring_key)
            .unwrap_or_else(|| implementation.attachment_owner().clone());
        index.entry(owner).or_default().push(position);
    }
    Ok(index)
}
