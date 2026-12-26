//! Both readers share the exact VRMETA2 field order. The public map remains
//! owned and editable. The index keeps the existing wire-level indirection.
use super::*;
use serde::{Deserializer, Serializer, de::Error as _};
use std::borrow::Borrow;

type TypeMap = OrderedMap<Text, TypeDescriptor>;
type FunctionMap = OrderedMap<Text, FunctionDescriptor>;

/// One module's full declarations, individually zstd-compressed in `VRMETA2\0`.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ModuleMetadataShard<T, F> {
    #[serde(
        serialize_with = "serialize_types",
        deserialize_with = "ReadTable::read",
        bound(serialize = "T: Borrow<TypeMap>", deserialize = "T: ReadTable")
    )]
    pub types: T,
    pub protocols: OrderedMap<Text, ProtocolDescriptor>,
    #[serde(
        serialize_with = "serialize_functions",
        deserialize_with = "ReadTable::read",
        bound(serialize = "F: Borrow<FunctionMap>", deserialize = "F: ReadTable")
    )]
    pub functions: F,
    pub implementations: List<(u32, ImplementationDescriptor)>,
    pub inherent_implementations: OrderedMap<Text, List<AssociatedImplementationSource>>,
    pub declaration_type_bindings: OrderedMap<Text, OrderedMap<Text, Option<Text>>>,
    pub declaration_context_bindings: OrderedMap<Text, OrderedMap<Text, Option<Text>>>,
    pub receiver_exchanges: OrderedMap<(Text, u32, u32, u32), ReceiverExchange>,
    pub receiver_projections: OrderedMap<(Text, u32, u32, u32), ReceiverProjection>,
    pub synchronous_bodies: OrderedMap<(Text, u32, u32, u32), SynchronousBody>,
}

fn serialize_types<T: Borrow<TypeMap>, S: Serializer>(
    types: &T,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    dedup_ordered_map::serialize(types.borrow(), serializer)
}

fn serialize_functions<F: Borrow<FunctionMap>, S: Serializer>(
    functions: &F,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    dedup_ordered_map::serialize(functions.borrow(), serializer)
}

trait ReadTable: Sized {
    fn read<'de, D: Deserializer<'de>>(input: D) -> Result<Self, D::Error>;
}

impl<V> ReadTable for OrderedMap<Text, V>
where
    V: dedup_ordered_map::DedupBucket + Serialize + serde::de::DeserializeOwned,
{
    fn read<'de, D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        dedup_ordered_map::deserialize(input)
    }
}

/// The binary writer emits its ordered keys separately from the descriptors.
/// Retain those sorted keys for borrowed lookup instead of building a tree
/// with one full declaration (possibly an AST) per alias.
pub(super) struct DescriptorSlots<V> {
    descriptors: List<V>,
    names: List<(Text, u32)>,
}

impl ReadTable for DescriptorSlots<FunctionDescriptor> {
    fn read<'de, D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        Self::decode(input, "function")
    }
}

impl ReadTable for DescriptorSlots<TypeDescriptor> {
    fn read<'de, D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        Self::decode(input, "type")
    }
}

impl<V> DescriptorSlots<V> {
    fn decode<'de, D: Deserializer<'de>>(input: D, kind: &str) -> Result<Self, D::Error>
    where
        V: Deserialize<'de>,
    {
        let (descriptors, names): (List<V>, List<(Text, u32)>) = Deserialize::deserialize(input)?;
        let mut used = List::with_capacity(descriptors.len());
        used.resize(descriptors.len(), false);
        let mut previous: Option<&Text> = None;
        for (name, slot) in &names {
            if previous.is_some_and(|prev| prev >= name) {
                return Err(D::Error::custom(format_args!(
                    "duplicate or unordered {kind} alias"
                )));
            }
            previous = Some(name);
            *used
                .get_mut(*slot as usize)
                .ok_or_else(|| D::Error::custom("metadata descriptor index out of bounds"))? = true;
        }
        if used.contains(&false) {
            return Err(D::Error::custom(format_args!(
                "unreferenced {kind} descriptor"
            )));
        }
        Ok(Self { descriptors, names })
    }

    pub(super) fn len(&self) -> usize {
        self.names.len()
    }

    pub(super) fn get(&self, key: &str) -> Option<&V> {
        let index = self
            .names
            .binary_search_by(|(name, _)| name.as_str().cmp(key))
            .ok()?;
        self.descriptors.get(self.names[index].1 as usize)
    }

    pub(super) fn unique(&self) -> &[V] {
        &self.descriptors
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&Text, &V)> {
        // Every index was checked before publishing these immutable arrays.
        self.names
            .iter()
            .map(|(key, slot)| (key, &self.descriptors[*slot as usize]))
    }
}

pub(super) type CompactShard =
    ModuleMetadataShard<DescriptorSlots<TypeDescriptor>, DescriptorSlots<FunctionDescriptor>>;
pub(super) struct CachedShard {
    pub(super) data: CompactShard,
    owned: OnceLock<Box<ModuleMetadataShard<TypeMap, FunctionMap>>>,
}

impl CachedShard {
    pub(super) fn new(data: CompactShard) -> Self {
        Self {
            data,
            owned: OnceLock::new(),
        }
    }

    // Only explicit map access needs an independently owned descriptor per
    // key. Materializing the entire index reads compact shards directly.
    pub(super) fn owned(&self) -> &ModuleMetadataShard<TypeMap, FunctionMap> {
        self.owned.get_or_init(|| {
            let data = &self.data;
            Box::new(ModuleMetadataShard {
                types: data
                    .types
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect(),
                protocols: data.protocols.clone(),
                functions: data
                    .functions
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect(),
                implementations: data.implementations.clone(),
                inherent_implementations: data.inherent_implementations.clone(),
                declaration_type_bindings: data.declaration_type_bindings.clone(),
                declaration_context_bindings: data.declaration_context_bindings.clone(),
                receiver_exchanges: data.receiver_exchanges.clone(),
                receiver_projections: data.receiver_projections.clone(),
                synchronous_bodies: data.synchronous_bodies.clone(),
            })
        })
    }
}
