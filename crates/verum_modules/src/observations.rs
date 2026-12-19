//! Exact module reads, including failed lookups, for incremental consumers.
//! Observations bind to their original registry, not to a caller-supplied key.
use crate::{ModuleId, ModuleInfo, ModuleRegistry, RegistryData};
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
            return std::ptr::eq(&*self.before.data, &*current.data);
        };
        let reads = recorder.reads.lock();
        reads.check(&self.before.data, current).is_ok()
    }

    /// Seal this operation's reads. Subsequent uses of retained registry
    /// clones cannot widen the dependencies of an already completed operation.
    pub fn finish(self) -> ModuleDependencies {
        let Some(recorder) = self.recorder else {
            return ModuleDependencies {
                before: self.before.data.clone(),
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
        if self.frozen {
            if std::ptr::eq(&*self.before, &*current.data) {
                return Ok(());
            }
            return Err("the frozen module registry snapshot was replaced".into());
        }
        self.reads.check(&self.before, current)
    }

    /// Reusing an earlier result must expose its dependencies to the caller,
    /// including the reads of a refusal when the queried inputs have changed.
    pub fn reuse_in(&self, current: &ModuleRegistry) -> Result<(), Text> {
        if self.frozen {
            if current.observations.is_some() {
                current.observe(|reads| reads.all = true);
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
        self.length |= source.length;
        self.empty |= source.empty;
        self.mutated |= source.mutated;
        self.alias_table |= source.alias_table;
        self.cog_name |= source.cog_name;
    }

    fn check(&self, before: &RegistryData, current: &ModuleRegistry) -> Result<(), Text> {
        if self.mutated {
            return Err("the observed module registry was modified during registration".into());
        }
        if std::ptr::eq(before, &*current.data) {
            return Ok(());
        }
        // Inspect the backing data directly. An observation can itself be
        // under validation, so going through registry getters would record
        // new reads and could lock the same recorder twice.
        let current = &*current.data;
        if self.cog_name && before.cog_name != current.cog_name {
            return Err("the cog name changed".into());
        }
        if self.alias_table && before.path_aliases != current.path_aliases {
            return Err("the module alias table changed".into());
        }
        if self.all && before.modules != current.modules {
            return Err("the observed module catalog changed".into());
        }
        if self.length && before.modules.len() != current.modules.len() {
            return Err("the number of registered modules changed".into());
        }
        if self.empty && before.modules.is_empty() != current.modules.is_empty() {
            return Err("the module registry changed between empty and nonempty".into());
        }
        // Choose a deterministic witness even when several reads changed.
        if let Some(id) = self
            .ids
            .iter()
            .filter(|id| !same_module(before.modules.get(*id), current.modules.get(*id)))
            .min()
        {
            let module = before
                .modules
                .get(id)
                .or_else(|| current.modules.get(id))
                .expect("one side of a changed module ID is present");
            return Err(format!("the registry entry for module `{}` changed", module.path).into());
        }
        if let Some(path) = self
            .paths
            .iter()
            .filter(|path| {
                !same_module(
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
                !same_module(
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
