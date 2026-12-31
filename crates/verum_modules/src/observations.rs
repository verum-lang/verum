//! Exact module reads, including failed lookups, for incremental consumers.
//! Observations bind to their original registry, not to a caller-supplied key.
use crate::{LayeredData, ModuleId, ModuleInfo, ModuleRegistry, RegistryData};
use parking_lot::Mutex;
use std::sync::Arc;
use verum_common::{Set, Shared, Text};

#[derive(Debug)]
pub(crate) struct Recorder {
    reads: Mutex<Reads>,
    parent: Option<Arc<Recorder>>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Reads {
    pub ids: Set<ModuleId>,
    pub paths: Set<Text>,
    pub aliases: Set<Text>,
    pub all: bool,
    // A nested operation used a frozen receipt, including its parent layer.
    // Equal module contents alone do not authorize a different backing.
    pub exact_backing: bool,
    pub length: bool,
    pub empty: bool,
    pub mutated: bool,
    pub alias_table: bool,
    pub cog_name: bool,
}

#[derive(Debug)]
pub struct ModuleObservations {
    before: Arc<ModuleRegistry>,
    recorder: Option<Arc<Recorder>>,
}

/// Fixed inputs of an operation performed against one immutable registry snapshot.
#[derive(Debug)]
pub struct ModuleDependencies {
    before: Shared<RegistryData>,
    before_parent: Option<Shared<RegistryData>>,
    reads: Reads,
    frozen: bool,
}

impl ModuleRegistry {
    /// Give one analysis an isolated registry and a receipt of its reads.
    /// Clones retain the recorder; writes make that receipt non-reusable.
    pub fn observe_reads(self: &Arc<Self>) -> (Self, ModuleObservations) {
        self.tracked(self.deep_clone())
    }

    /// Observe a declaration transaction, sharing the session's ID allocator.
    pub fn observe_snapshot(&self) -> (Self, ModuleObservations) {
        if self.frozen && self.observations.is_none() {
            return (
                self.clone(),
                ModuleObservations {
                    before: Arc::new(self.clone()),
                    recorder: None,
                },
            );
        }
        Arc::new(self.clone()).tracked(self.clone())
    }

    fn tracked(self: &Arc<Self>, mut registry: Self) -> (Self, ModuleObservations) {
        let recorder = Arc::new(Recorder {
            reads: Mutex::new(Reads::default()),
            parent: self.observations.clone(),
        });
        registry.observations = Some(recorder.clone());
        (
            registry,
            ModuleObservations {
                before: self.clone(),
                recorder: Some(recorder),
            },
        )
    }

    pub(crate) fn observe(&self, operation: impl Fn(&mut Reads)) {
        let mut current = self.observations.as_deref();
        while let Some(recorder) = current {
            operation(&mut recorder.reads.lock());
            current = recorder.parent.as_deref();
        }
    }

    pub(crate) fn observe_mutation(&self) {
        self.observe(|reads| reads.mutated = true);
    }
}

impl ModuleObservations {
    /// Retain only the current generation after validating every recorded read.
    /// Failed comparisons leave the original evidence intact.
    pub fn rebase_if_unchanged(&mut self, current: Arc<ModuleRegistry>) -> bool {
        if !self.unchanged(&current) {
            return false;
        }
        self.before = current;
        true
    }

    pub fn unchanged(&self, current: &ModuleRegistry) -> bool {
        let Some(recorder) = &self.recorder else {
            return self.before.layered().same_backing(current.layered());
        };
        let reads = recorder.reads.lock();
        reads.check(self.before.layered(), current.layered()).is_ok()
    }

    /// Rebase onto `current` when every recorded read still resolves to either an
    /// identical `ModuleInfo` or a module whose exported interface is unchanged
    /// according to `same_interface` (T5636 / M4B).
    ///
    /// Structural registry metadata (`id`, `path`, `file_id`, `profile`, `exports`,
    /// `imports`, `children`, `parent`, `cog_name`, `alias_table`, module count)
    /// MUST still match exactly; only body-only changes inside a dependency module
    /// whose interface + inferred properties are unchanged qualify for reuse.
    pub fn rebase_if_interface_unchanged(
        &mut self,
        current: Arc<ModuleRegistry>,
        same_interface: impl Fn(ModuleId, &ModuleInfo, &ModuleInfo) -> bool,
    ) -> bool {
        let unchanged = match &self.recorder {
            None => self.before.layered().same_backing(current.layered()),
            Some(recorder) => {
                let reads = recorder.reads.lock();
                reads
                    .check_with(self.before.layered(), current.layered(), |before, after| {
                        match (before, after) {
                            (Some(a), Some(b)) => {
                                same_module(Some(a), Some(b))
                                    || (a.id == b.id
                                        && a.path == b.path
                                        && a.file_id == b.file_id
                                        && a.profile == b.profile
                                        && same_exports_span_insensitive(&a.exports, &b.exports)
                                        && same_span_insensitive(&a.imports, &b.imports)
                                        && a.children == b.children
                                        && a.parent == b.parent
                                        && same_interface(a.id, a, b))
                            }
                            (None, None) => true,
                            _ => false,
                        }
                    })
                    .is_ok()
            }
        };
        if !unchanged {
            return false;
        }
        self.before = current;
        true
    }

    /// Seal this operation's reads. Subsequent uses of retained registry
    /// clones cannot widen the dependencies of an already completed operation.
    pub fn finish(self) -> ModuleDependencies {
        let Some(recorder) = self.recorder else {
            return ModuleDependencies {
                before: self.before.data.clone(),
                before_parent: self.before.parent.clone(),
                reads: Reads::default(),
                frozen: true,
            };
        };
        let reads = match Arc::try_unwrap(recorder) {
            Ok(recorder) => recorder.reads.into_inner(),
            Err(recorder) => recorder.reads.lock().clone(),
        };
        ModuleDependencies {
            before: self.before.data.clone(),
            before_parent: self.before.parent.clone(),
            reads,
            frozen: false,
        }
    }
}

impl ModuleDependencies {
    /// Return every module path read directly or by ID during the observed
    /// operation against `registry` (used by M2C-4 PreludeSeed owner discovery).
    pub fn observed_module_paths(&self, registry: &ModuleRegistry) -> Set<Text> {
        let mut paths = self.reads.paths.clone();
        for id in &self.reads.ids {
            if let Some(info) = registry.get(*id) {
                paths.insert(Text::from(info.path.to_string()));
            }
        }
        paths
    }

    /// Check the actual inputs. Mutating an observed registry prevents reuse,
    /// even when its parent still has the same immutable starting generation.
    pub fn unchanged(&self, current: &ModuleRegistry) -> bool {
        self.check(current).is_ok()
    }

    /// Validate the sealed reads and identify a changed input on refusal.
    pub fn check(&self, current: &ModuleRegistry) -> Result<(), Text> {
        let before = LayeredData {
            local: &*self.before,
            parent: self.before_parent.as_deref(),
        };
        let current_view = current.layered();
        if self.frozen {
            if before.same_backing(current_view) {
                return Ok(());
            }
            return Err("the frozen module registry snapshot was replaced".into());
        }
        self.reads.check(before, current_view)
    }

    /// Reusing an earlier result must expose its dependencies to the caller,
    /// including the reads of a refusal when the queried inputs have changed.
    pub fn reuse_in(&self, current: &ModuleRegistry) -> Result<(), Text> {
        if self.frozen {
            if current.observations.is_some() {
                current.observe(|reads| reads.exact_backing = true);
            }
            return self.check(current);
        }
        current.observe(|reads| reads.include(&self.reads));
        self.check(current)
    }
}

impl Reads {
    fn include(&mut self, source: &Self) {
        self.ids.extend(source.ids.iter().copied());
        self.paths.extend(source.paths.iter().cloned());
        self.aliases.extend(source.aliases.iter().cloned());
        self.all |= source.all;
        self.exact_backing |= source.exact_backing;
        self.length |= source.length;
        self.empty |= source.empty;
        self.mutated |= source.mutated;
        self.alias_table |= source.alias_table;
        self.cog_name |= source.cog_name;
    }

    fn check(&self, before: LayeredData<'_>, current: LayeredData<'_>) -> Result<(), Text> {
        self.check_with(before, current, same_module)
    }

    fn check_with(
        &self,
        before: LayeredData<'_>,
        current: LayeredData<'_>,
        same_entry: impl Fn(Option<&Shared<ModuleInfo>>, Option<&Shared<ModuleInfo>>) -> bool,
    ) -> Result<(), Text> {
        if self.mutated {
            return Err("the observed module registry was modified during registration".into());
        }
        if before.same_backing(current) {
            return Ok(());
        }
        // Inspect the backing data directly. An observation can itself be
        // under validation, so going through registry getters would record
        // new reads and could lock the same recorder twice.
        if self.exact_backing {
            return Err("the frozen module registry snapshot was replaced".into());
        }
        if self.cog_name && before.cog_name() != current.cog_name() {
            return Err("the cog name changed".into());
        }
        if self.alias_table && !before.same_alias_table(current) {
            return Err("the module alias table changed".into());
        }
        if self.all {
            let same_catalog = before.module_count() == current.module_count()
                && before
                    .iter_modules()
                    .all(|(id, info)| same_entry(Some(info), current.get_by_id_ref(*id)));
            if !same_catalog {
                return Err("the observed module catalog changed".into());
            }
        }
        if self.length && before.module_count() != current.module_count() {
            return Err("the number of registered modules changed".into());
        }
        if self.empty && before.is_empty() != current.is_empty() {
            return Err("the module registry changed between empty and nonempty".into());
        }
        // Choose a deterministic witness even when several reads changed.
        if let Some(id) = self
            .ids
            .iter()
            .filter(|id| !same_entry(before.get_by_id_ref(**id), current.get_by_id_ref(**id)))
            .min()
        {
            let module = before
                .get_by_id_ref(*id)
                .or_else(|| current.get_by_id_ref(*id))
                .expect("one side of a changed module ID is present");
            return Err(format!("the registry entry for module `{}` changed", module.path).into());
        }
        if let Some(path) = self
            .paths
            .iter()
            .filter(|path| {
                !same_entry(
                    before.lookup_by_path(path).as_ref(),
                    current.lookup_by_path(path).as_ref(),
                )
            })
            .min()
        {
            return Err(format!("the lookup of module `{path}` changed").into());
        }
        if let Some(path) = self
            .aliases
            .iter()
            .filter(|path| {
                !same_entry(
                    before.lookup_by_path_aliased(path).as_ref(),
                    current.lookup_by_path_aliased(path).as_ref(),
                )
            })
            .min()
        {
            return Err(format!("the lookup of module `{path}` through aliases changed").into());
        }
        Ok(())
    }
}

fn same_module(before: Option<&Shared<ModuleInfo>>, current: Option<&Shared<ModuleInfo>>) -> bool {
    match (before, current) {
        (Some(before), Some(current)) => std::ptr::eq(&**before, &**current) || before == current,
        (None, None) => true,
        _ => false,
    }
}

fn same_span_insensitive<T: serde::Serialize + ?Sized>(a: &T, b: &T) -> bool {
    let mut ha = blake3::Hasher::new();
    crate::interface_fingerprint::hash_span_insensitive(&mut ha, a);
    let mut hb = blake3::Hasher::new();
    crate::interface_fingerprint::hash_span_insensitive(&mut hb, b);
    ha.finalize() == hb.finalize()
}

fn same_exports_span_insensitive(a: &crate::ExportTable, b: &crate::ExportTable) -> bool {
    let mut ea: Vec<(&str, &crate::ExportedItem)> =
        a.all_exports().map(|(k, v)| (k.as_str(), v)).collect();
    let mut eb: Vec<(&str, &crate::ExportedItem)> =
        b.all_exports().map(|(k, v)| (k.as_str(), v)).collect();
    if ea.len() != eb.len() {
        return false;
    }
    ea.sort_unstable_by_key(|(k, _)| *k);
    eb.sort_unstable_by_key(|(k, _)| *k);
    same_span_insensitive(&ea, &eb)
}
