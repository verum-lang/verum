//! Declaration facts for one append-only sequence of validated archive members.
//! Local IDs are meaningful only with their index in this exact sequence.
//! No selected bodies, inferred targets or caller requests live here.

use super::{List, Map, Maybe, SymbolGraph, Text, TypeId, VbcModule};
use std::{borrow::Cow, cell::OnceCell};
use verum_common::qualified_name::qualify_module_name;
use verum_vbc::intrinsics::registry::AllocationIntrinsic;
use verum_vbc::{module::FunctionDescriptor, types::TypeDescriptor};

type Location = (usize, u32);

pub(super) struct Entry<'m> {
    pub name: &'m str,
    pub module: &'m VbcModule,
    pub desc_by_id: Map<u32, &'m FunctionDescriptor>,
    pub fn_name_by_id: Map<u32, &'m str>,
    pub external_name_by_id: Map<u32, &'m str>,
    pub type_by_id: Map<u32, &'m TypeDescriptor>,
    methods: OnceCell<Map<&'m str, List<u32>>>,
}

impl Entry<'_> {
    /// Both T.method and promoted names such as mod.T.method can own a
    /// surface. Only build this index for an entry with surface requests.
    pub fn methods_for(&self, owner: &str) -> Maybe<&List<u32>> {
        self.methods
            .get_or_init(|| {
                let mut by_type = Map::<_, List<_>>::new();
                for (&fid, &name) in &self.fn_name_by_id {
                    let Some((first, rest)) = name.split_once('.') else {
                        continue;
                    };
                    by_type.entry(first).or_default().push(fid);
                    if let Some((prefix, _)) = rest.rsplit_once('.') {
                        let penult = prefix.rsplit('.').next().unwrap_or_default();
                        if penult != first {
                            by_type.entry(penult).or_default().push(fid);
                        }
                    }
                }
                by_type
            })
            .get_borrowed(owner)
    }
}

/// The last two segments and the final segment, including empty segments.
pub(super) fn method_keys(name: &str) -> Maybe<(&str, &str)> {
    let (prefix, method) = name.rsplit_once('.')?;
    let start = prefix.rfind('.').map_or(0, |dot| dot + 1);
    Some((&name[start..], method))
}

#[derive(Default)]
pub(super) struct RetentionIndex<'m> {
    pub primary: usize,
    pub entries: List<Entry<'m>>,
    pub methods_by_suffix2: Map<&'m str, List<Location>>,
    pub methods_by_bare: Map<&'m str, List<Location>>,
    pub auxiliary_methods: Map<&'m str, List<Location>>,
    pub allocations: Map<AllocationIntrinsic, List<Location>>,
    pub witnesses: Map<([u8; 32], Text), List<Location>>,
    pub open_members: Map<Text, List<Location>>,
    // Only synthesized rooted spellings require owned storage.
    declarations: Map<Cow<'m, str>, Location>,
    alias_rows: List<(&'m str, &'m str)>,
    pub pending_aliases: Map<&'m str, Maybe<&'m str>>,
    suffixes: Map<&'m str, Location>,
    graph: Maybe<&'m SymbolGraph>,
    aliases: Map<&'m str, Location>,
}

impl<'m> RetentionIndex<'m> {
    pub fn new(primary: usize) -> Self {
        Self {
            primary,
            entries: List::with_capacity(primary),
            ..Self::default()
        }
    }

    pub fn with_graph(primary: usize, graph: &'m SymbolGraph) -> Self {
        Self {
            graph: Some(graph),
            ..Self::new(primary)
        }
    }

    pub fn lookup(&self, name: &str) -> Maybe<&Location> {
        self.declarations
            .get_borrowed(name)
            .or_else(|| self.aliases.get_borrowed(name))
            .or_else(|| {
                // A relative spelling is useful only if no exact owner exists.
                // Even an undecoded alias must outrank an unrelated suffix.
                let suffix = self.suffixes.get_borrowed(name)?;
                (!self.graph.is_some_and(|g| g.has_symbol(name))).then_some(suffix)
            })
    }

    /// Append complete waves in decode order. A newly available declaration
    /// can shadow a previous alias, including in the middle of a chain.
    /// Resolve aliases afresh after all declarations become visible.
    pub fn append(&mut self, members: &'m [(String, VbcModule)]) {
        for (name, module) in members {
            self.index_entry(name, module);
        }
        self.aliases.clear();
        let mut pending = self.alias_rows.clone();
        while !pending.is_empty() {
            let before = pending.len();
            pending.retain(|&(alias, target)| {
                if self.lookup(alias).is_some() {
                    return false;
                }
                if let Some(&loc) = self.lookup(target) {
                    self.aliases.insert(alias, loc);
                    return false;
                }
                true
            });
            if before == pending.len() {
                break;
            }
        }
        // Only qualified edges can request another archive owner. A later
        // wave may turn an alias into an exact declaration, so never append
        // to stale unresolved rows.
        self.pending_aliases.clear();
        for (alias, target) in pending {
            if alias.contains('.') && target.contains('.') {
                // A conflicting key has no unique owner, even if a real
                // function with this spelling happens to call one target.
                self.pending_aliases
                    .entry(alias)
                    .and_modify(|prior| {
                        if *prior != Some(target) {
                            *prior = None;
                        }
                    })
                    .or_insert(Some(target));
            }
        }
    }

    fn index_entry(&mut self, name: &'m str, module: &'m VbcModule) {
        let idx = self.entries.len();
        let mut entry = Entry {
            name,
            module,
            desc_by_id: Map::with_capacity(module.functions.len()),
            fn_name_by_id: Map::with_capacity(module.functions.len()),
            external_name_by_id: Map::with_capacity(module.external_function_names.len()),
            type_by_id: Map::with_capacity(module.types.len()),
            methods: OnceCell::new(),
        };
        for f in &module.functions {
            let id = f.id.0;
            entry.desc_by_id.insert(id, f);
            if let Some(operation) = f.intrinsic_name
                .and_then(|id| module.get_string(id))
                .and_then(AllocationIntrinsic::from_marker)
            {
                self.allocations.entry(operation).or_default().push((idx, id));
            }
            let Some(raw) = module.get_string(f.name) else {
                continue;
            };
            entry.fn_name_by_id.insert(id, raw);
            let loc = (idx, id);
            if idx < self.primary {
                if let Some((suffix, method)) = method_keys(raw) {
                    self.methods_by_suffix2.entry(suffix).or_default().push(loc);
                    self.methods_by_bare.entry(method).or_default().push(loc);
                }
            } else if f.has_source_body
                && f.has_definition()
                && f.source_receiver.is_some()
                && f.source_signature.is_some()
                && let Some(origin) = f.origin_module.and_then(|id| module.get_string(id))
                && !origin.is_empty()
                && raw
                    .strip_prefix(origin)
                    .is_some_and(|tail| tail.starts_with('.'))
            {
                // Private dependency methods never enlarge bare dispatch.
                self.auxiliary_methods.entry(raw).or_default().push(loc);
            }
        }
        for (fid, sid) in &module.external_function_names {
            if let Some(external) = module.get_string(*sid) {
                entry.external_name_by_id.insert(fid.0, external);
            }
        }
        for ty in &module.types {
            entry.type_by_id.insert(ty.id.0, ty);
        }

        // Keep first-wins priority within each tier. Synthesized Type.method
        // keys must never occupy an exact declaration's slot.
        for (&id, &raw) in &entry.fn_name_by_id {
            let loc = (idx, id);
            self.declarations.entry(Cow::Borrowed(raw)).or_insert(loc);
            let canonical = qualify_module_name(name, raw);
            if canonical.as_str() != raw {
                self.declarations
                    .entry(Cow::Owned(canonical.into_string()))
                    .or_insert(loc);
            }
            if let Some((suffix, _)) = method_keys(raw)
                && suffix.len() < raw.len()
            {
                self.suffixes.entry(suffix).or_insert(loc);
            }
        }
        for f in &module.functions {
            let Some(raw) = module.get_string(f.name) else {
                continue;
            };
            let owner = f
                .origin_module
                .and_then(|id| module.get_string(id))
                .unwrap_or(&module.name);
            if owner != name {
                self.declarations
                    .entry(Cow::Owned(qualify_module_name(owner, raw).into_string()))
                    .or_insert((idx, f.id.0));
            }
        }
        for (alias, _, target) in &module.mount_aliases {
            if let (Some(alias), Some(target)) =
                (module.get_string(*alias), module.get_string(*target))
                && !alias.is_empty()
                && !target.is_empty()
                && alias != target
            {
                self.alias_rows.push((alias, target));
            }
        }
        // Include auxiliary witnesses and open protocol selectors. A slot
        // only counts when the body belongs to this implementation scope.
        for owner in &module.types {
            for row in owner.protocols.iter().chain(&owner.blanket_implementations) {
                let Some(application) = &row.application else {
                    continue;
                };
                let Some(protocol) = module.get_type(TypeId(row.protocol.0)) else {
                    continue;
                };
                for member in &protocol.variants {
                    let Some(&raw) = row.methods.get(member.tag as usize) else {
                        continue;
                    };
                    let Some(body) = entry.desc_by_id.get(&raw) else {
                        continue;
                    };
                    if body.source_definition.and_then(|d| d.implementation_scope)
                        != Some(application.scope)
                    {
                        continue;
                    }
                    if let Some(member) = module.get_string(member.name) {
                        self.witnesses
                            .entry((application.scope, Text::from(member)))
                            .or_default()
                            .push((idx, raw));
                        if let Some(owner) = module.get_string(protocol.name)
                            && let Ok(origin) = verum_vbc::module::declaration_origin(
                                &module.name,
                                protocol.origin_module,
                                |id| module.get_string(id),
                            )
                        {
                            let identity = qualify_module_name(origin, owner);
                            let selector = Text::from(format!("{identity}.{member}"));
                            self.open_members
                                .entry(selector)
                                .or_default()
                                .push((idx, raw));
                        }
                    }
                }
            }
        }
        self.entries.push(entry);
    }
}
